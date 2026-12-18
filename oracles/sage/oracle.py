"""Angreal v0 local oracle. Run with `sage -python oracle.py`."""

import contextlib
import json
import math
import os
import select
import subprocess
import sys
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


def worker(output):
    import sage.all  # Load native libraries before advertising readiness.

    output.write(b"ready\n")
    output.flush()
    while frame := sys.stdin.buffer.readline(FRAME_LIMIT + 1):
        solve(output, parse_frame(frame))


def solve(output, request):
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


class ResourceLimit(Exception):
    pass


class ClientClosed(Exception):
    pass


class SageWorker:
    """Keep Sage warm while the parent independently monitors each request."""

    def __init__(self, psutil, limits):
        self.psutil = psutil
        self.limits = limits
        self.process = None

    def close(self):
        if self.process is not None:
            self.process.kill()
            self.process.wait()
            self.process.stdin.close()
            self.process.stdout.close()
            self.process = None

    def start(self, check):
        self.process = subprocess.Popen(
            [sys.executable, os.path.abspath(__file__), "--worker"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0,
        )
        self.monitor = self.psutil.Process(self.process.pid)
        if self.transfer(b"", check) != b"ready\n":
            raise OSError("Sage worker did not report readiness")

    def warm_up(self):
        # The client has a separate handshake deadline. Do not charge cold
        # imports to the first proof request or confuse startup with solving.
        started = time.monotonic()

        def check():
            if time.monotonic() - started >= 25:
                raise ResourceLimit("Sage startup exceeded 25 s")
            if self.monitor.memory_info().rss > max(512 * 1024**2, self.limits[2]):
                raise ResourceLimit("Sage startup exceeded its RSS allowance")

        self.start(check)

    def exchange(self, frame):
        cpu, wall, memory = self.limits
        started = time.monotonic()
        baseline = self.cpu_seconds() if self.process is not None else 0.0

        def check_limits():
            if time.monotonic() - started >= wall:
                raise ResourceLimit(f"wall deadline exceeded ({wall:g} s)")
            if self.cpu_seconds() - baseline >= cpu:
                raise ResourceLimit(f"CPU deadline exceeded ({cpu} s)")
            if self.monitor.memory_info().rss > memory:
                raise ResourceLimit(f"worker RSS exceeded {memory // 1024**2} MiB")

        if self.process is None:
            self.start(check_limits)
        return self.transfer(frame, check_limits)

    def transfer(self, frame, check_limits):
        source, sink = self.process.stdout.fileno(), self.process.stdin.fileno()
        client = sys.stdin.fileno()
        os.set_blocking(sink, False)
        poller = select.poll()
        poller.register(client, select.POLLHUP | select.POLLERR)
        poller.register(source, select.POLLIN)
        if frame:
            poller.register(sink, select.POLLOUT)
        pending = memoryview(frame)
        response = bytearray()
        while True:
            check_limits()
            events = poller.poll(20)
            if any(fd == client for fd, _ in events):
                raise ClientClosed
            for fd, _ in events:
                if fd == sink:
                    try:
                        pending = pending[os.write(sink, pending):]
                    except BlockingIOError:
                        continue
                    if not pending:
                        poller.unregister(sink)
                elif fd == source:
                    data = os.read(source, 65536)
                    if not data:
                        raise OSError("Sage worker closed its response stream")
                    response.extend(data)
                    if len(response) > FRAME_LIMIT:
                        raise ResourceLimit("response exceeds 1 MiB")
                    if b"\n" in data:
                        if not response.endswith(b"\n") or response.count(b"\n") != 1:
                            raise OSError("Sage worker did not return one bounded frame")
                        check_limits()
                        return response

    def cpu_seconds(self):
        times = self.monitor.cpu_times()
        return times.user + times.system


def main(output):
    # Keep the worker slot accessible to cleanup on every session exit.
    with contextlib.ExitStack() as cleanup:
        session(output, cleanup)


def session(output, cleanup):
    solver = None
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
        if solver is None and request.get("type") == "hello":
            if not safe_correlation(identifier):
                reply(output, "hello_result", "", error={
                    "code": "resource_limit", "message": "id is too large to echo"})
                return
            try:
                caps = limits()
                import psutil  # Verify the RSS monitor is available before accepting.
                from sage.version import version
            except (ImportError, ValueError) as failure:
                reply(output, "hello_result", identifier, error={
                    "code": "internal", "message": str(failure)[:512]})
                return
            solver = SageWorker(psutil, caps)
            cleanup.callback(solver.close)
            try:
                solver.warm_up()
            except ClientClosed:
                return
            except (ResourceLimit, OSError, psutil.Error) as failure:
                reply(output, "hello_result", identifier, error={
                    "code": "resource_limit" if isinstance(failure, ResourceLimit) else "internal",
                    "message": str(failure)[:512],
                })
                return
            reply(output, "hello_result", identifier, oracle={
                "name": "sage", "version": f"2+sage-{version}", "capabilities": [KIND],
            })
            continue
        if solver is None or request.get("type") != "request" or not isinstance(request.get("kind"), str):
            return
        kind = request["kind"]
        if not safe_correlation(identifier, kind):
            error(output, "", "", "resource_limit", "id or kind is too large to echo")
            return
        if kind != KIND:
            error(output, identifier, kind, "unsupported", "unknown certificate kind")
            continue
        try:
            answer = solver.exchange(frame)
        except ClientClosed:
            return
        except ResourceLimit as failure:
            solver.close()
            error(output, identifier, kind, "resource_limit", str(failure))
        except (OSError, psutil.Error) as failure:
            solver.close()
            error(output, identifier, kind, "internal", str(failure))
        else:
            output.write(answer)
            output.flush()


if __name__ == "__main__":
    with protocol_output() as output:
        try:
            if sys.argv[1:2] == ["--worker"]:
                worker(output)
            else:
                main(output)
        except BrokenPipeError:
            pass  # The client went away while the response was in flight.
