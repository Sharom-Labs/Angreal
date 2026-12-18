"""Angreal v0 local oracle. Run with `sage -python oracle.py`."""

import json
import math
import os
import resource
import select
import signal
import subprocess
import sys
import tempfile
import time

PROTOCOL = "angreal/0"
KIND = "ideal_membership"
FRAME_LIMIT = 1024 * 1024
COEFFICIENT_LIMIT = 4096


def limits():
    def positive(name, default, parse):
        try:
            value = parse(os.environ.get(name, default))
            if not math.isfinite(value) or not 0 < value <= 2**31 - 1:
                raise ValueError
        except (ValueError, OverflowError):
            unit = "a positive integer" if parse is int else "a positive number"
            raise ValueError(f"{name} must be {unit} (at most {2**31 - 1})") from None
        return value

    return (
        positive("ANGREAL_SAGE_CPU_SECONDS", "7", int),
        positive("ANGREAL_SAGE_WALL_SECONDS", "8", float),
        positive("ANGREAL_SAGE_MEMORY_MIB", "512", int) * 1024 * 1024,
    )


def protocol_output():
    # Preserve the protocol pipe separately and redirect the *descriptor*, so
    # C-level Singular messages and Python's stdout both go to stderr.
    output = os.fdopen(os.dup(1), "wb")
    os.dup2(2, 1)
    return output


def encode_frame(message_type, identifier, **fields):
    message = {"protocol": PROTOCOL, "type": message_type, "id": identifier, **fields}
    encoder = json.JSONEncoder(ensure_ascii=True, separators=(",", ":"))
    encoded = bytearray()
    for part in encoder.iterencode(message):
        # ASCII output has one byte per character. Leave room for LF.
        if len(encoded) + len(part) >= FRAME_LIMIT:
            raise OverflowError("response exceeds 1 MiB")
        encoded.extend(part.encode("ascii"))
    encoded.append(10)
    return encoded


def reply(output, message_type, identifier, **fields):
    output.write(encode_frame(message_type, identifier, **fields))
    output.flush()


def reject_constant(text):
    raise ValueError(f"non-JSON constant: {text}")


def parse_frame(frame):
    return json.loads(frame.decode("utf-8"), parse_constant=reject_constant)


def safe_correlation(identifier, kind=""):
    # Reserve space for errors with escaped Unicode, not just the echo.
    return len(json.dumps([identifier, kind], ensure_ascii=True)) <= FRAME_LIMIT - 8192


def integer(value, limit):
    if type(value) is not int or not 0 <= value <= limit:
        raise ValueError(f"expected an integer in [0, {limit}]")
    return value


def polynomial(raw, ring, variables, rationals):
    if not isinstance(raw, list):
        raise ValueError("expected a polynomial array")
    entries = {}
    previous = None
    for term in raw:
        if not isinstance(term, list) or len(term) != 2:
            raise ValueError("expected [coefficient, powers]")
        coefficient, powers = term
        if not isinstance(coefficient, str) or len(coefficient) > COEFFICIENT_LIMIT:
            raise ValueError("expected a bounded rational string")
        value = rationals(coefficient)
        if not value or str(value) != coefficient:
            raise ValueError("expected a nonzero canonical rational")
        if not isinstance(powers, list):
            raise ValueError("expected a powers array")
        dense, sparse = [0] * max(1, variables), []
        for power in powers:
            if not isinstance(power, list) or len(power) != 2:
                raise ValueError("expected [index, exponent]")
            index = integer(power[0], variables - 1)
            exponent = integer(power[1], 2**31 - 1)
            if exponent == 0 or (sparse and sparse[-1][0] >= index):
                raise ValueError("noncanonical monomial")
            dense[index] = exponent
            sparse.append((index, exponent))
        if sum(dense) > 2**31 - 1:
            raise ValueError("monomial degree exceeds the oracle limit")
        if previous is not None and previous >= sparse:
            raise ValueError("noncanonical polynomial order")
        previous = sparse
        entries[tuple(dense)] = value
    return ring(entries)


def encode(polynomial):
    terms = []
    for dense, coefficient in polynomial.dict().items():
        sparse = [(index, int(exponent)) for index, exponent in enumerate(dense) if exponent]
        if coefficient:
            text = str(coefficient)
            if len(text) > COEFFICIENT_LIMIT:
                raise OverflowError(f"coefficient exceeds {COEFFICIENT_LIMIT} characters")
            terms.append([text, sparse])
    return sorted(terms, key=lambda term: term[1])


def membership(payload):
    from sage.all import PolynomialRing, QQ

    if not isinstance(payload, dict):
        raise ValueError("expected an input object")
    count = integer(payload.get("variables"), 128)
    hypotheses = payload.get("hypotheses")
    if not isinstance(hypotheses, list) or len(hypotheses) > 64:
        raise ValueError("expected up to 64 hypotheses")
    # Always use the multivariate interface, even for scalar and univariate
    # problems, so `.dict()` and `.lift()` have a single representation.
    ring = PolynomialRing(QQ, max(1, count), "x", implementation="singular")
    generators = [polynomial(raw, ring, count, QQ) for raw in hypotheses]
    goal = polynomial(payload.get("goal"), ring, count, QQ)
    if not goal:
        return [[] for _ in generators]
    if not generators:
        return None
    ideal = ring.ideal(generators)
    try:
        cofactors = goal.lift(ideal)
    except ValueError:
        return None
    if len(cofactors) != len(generators) or sum(
        (c * h for c, h in zip(cofactors, generators)), ring.zero()
    ) != goal:
        raise RuntimeError("lift did not return a certificate for the supplied generators")
    return [encode(polynomial) for polynomial in cofactors]


def error(output, identifier, kind, code, message):
    reply(output, "response", identifier, kind=kind, status="error",
          error={"code": code, "message": message[:512]})


def worker(output, seconds):
    # A worker lives for exactly one request. The hard limit is inherited;
    # the soft limit is set before importing Sage or evaluating the request.
    _, hard = resource.getrlimit(resource.RLIMIT_CPU)
    if hard != resource.RLIM_INFINITY:
        seconds = min(seconds, hard)
    resource.setrlimit(resource.RLIMIT_CPU, (seconds, hard))
    request = parse_frame(sys.stdin.buffer.read(FRAME_LIMIT))
    identifier, kind = request["id"], request["kind"]
    try:
        cofactors = membership(request.get("input"))
        if cofactors is None:
            reply(output, "response", identifier, kind=kind, status="not_found")
        else:
            reply(output, "response", identifier, kind=kind, status="ok",
                  certificate={"cofactors": cofactors})
    except (ValueError, TypeError, ZeroDivisionError) as failure:
        error(output, identifier, kind, "invalid_input", str(failure))
    except (MemoryError, OverflowError) as failure:
        error(output, identifier, kind, "resource_limit", str(failure) or "worker ran out of memory")
    except Exception as failure:
        error(output, identifier, kind, "internal", str(failure))


def supervise(output, frame, identifier, kind, caps):
    """Return False when the client has closed stdin. Always reap the worker."""
    import psutil

    cpu, wall, memory = caps
    with tempfile.TemporaryFile() as request, tempfile.TemporaryFile() as response:
        request.write(frame)
        request.seek(0)
        started = time.monotonic()
        child = subprocess.Popen(
            [sys.executable, os.path.abspath(__file__), "--worker", str(cpu)],
            stdin=request, stdout=response,
        )
        try:
            poller = select.poll()
            poller.register(sys.stdin.fileno(), select.POLLHUP | select.POLLERR)
            monitor = psutil.Process(child.pid)
            while True:
                if poller.poll(0):
                    return False
                status = child.poll()
                if status is not None:
                    break
                if time.monotonic() - started >= wall:
                    error(output, identifier, kind, "resource_limit", f"wall deadline exceeded ({wall:g} s)")
                    return True
                try:
                    rss = monitor.memory_info().rss
                except psutil.NoSuchProcess:
                    # The worker exited after poll(); collect it on the next pass.
                    continue
                if rss > memory:
                    error(output, identifier, kind, "resource_limit", f"worker RSS exceeded {memory // 1024**2} MiB")
                    return True
                if poller.poll(20):
                    return False
            if status == -signal.SIGXCPU:
                error(output, identifier, kind, "resource_limit", f"CPU deadline exceeded ({cpu} s)")
            elif status:
                error(output, identifier, kind, "internal", f"Sage worker exited with status {status}")
            else:
                response.seek(0)
                result = response.read(FRAME_LIMIT + 1)
                if len(result) > FRAME_LIMIT or not result.endswith(b"\n"):
                    error(output, identifier, kind, "internal", "Sage worker did not return a bounded frame")
                else:
                    output.write(result)
                    output.flush()
            return True
        finally:
            child.kill()
            child.wait()


def main(output):
    greeted = False
    while frame := sys.stdin.buffer.readline(FRAME_LIMIT + 1):
        if len(frame) > FRAME_LIMIT or not frame.endswith(b"\n"):
            return
        try:
            request = parse_frame(frame)
        except (UnicodeError, ValueError, RecursionError):
            return
        if not isinstance(request, dict) or request.get("protocol") != PROTOCOL:
            return
        identifier = request.get("id")
        if not isinstance(identifier, str):
            return
        if not greeted and request.get("type") == "hello":
            if not safe_correlation(identifier):
                return
            try:
                caps = limits()
                import psutil  # Verify the RSS monitor is available before accepting.
                from sage.version import version
            except (ImportError, ValueError) as failure:
                reply(output, "hello_result", identifier, error={
                    "code": "internal", "message": str(failure)[:512]})
                return
            reply(output, "hello_result", identifier, oracle={
                "name": "sage", "version": f"2+sage-{version}", "capabilities": [KIND],
            })
            greeted = True
            continue
        if not greeted or request.get("type") != "request" or not isinstance(request.get("kind"), str):
            return
        kind = request["kind"]
        if not safe_correlation(identifier, kind):
            return
        if kind != KIND:
            error(output, identifier, kind, "unsupported", "unknown certificate kind")
            continue
        if not supervise(output, frame, identifier, kind, caps):
            return


if __name__ == "__main__":
    with protocol_output() as output:
        try:
            if sys.argv[1:2] == ["--worker"]:
                worker(output, int(sys.argv[2]))
            else:
                main(output)
        except BrokenPipeError:
            pass  # The client went away while the response was in flight.
