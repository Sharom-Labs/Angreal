"""Angreal v0 local oracle. Run with `sage -python oracle.py`."""

import json
import os
import resource
import select
import signal
import sys


def watch_client():
    """Kill this oracle when its client closes stdin, even mid-computation.

    Lean starts the oracle in its own session, so a client that dies during a
    request (an editor killing its worker, Ctrl-C on `lake build`) would leave
    Sage computing. Singular holds the GIL, so a thread cannot watch; a process
    forked before Sage is imported polls stdin for hang-up instead.
    """
    oracle = os.getpid()
    if os.fork() != 0:
        return
    # Hold no pipe the client reads, so the client still sees EOF if we crash.
    devnull = os.open(os.devnull, os.O_RDWR)
    os.dup2(devnull, 1)
    os.dup2(devnull, 2)
    poller = select.poll()
    poller.register(0, select.POLLHUP)
    while os.getppid() == oracle:
        if poller.poll(250):
            try:
                os.kill(oracle, signal.SIGKILL)
            except ProcessLookupError:
                pass
            break
    os._exit(0)


def limit_cpu():
    """Backstop: bound the cumulative CPU seconds of the whole session."""
    seconds = int(os.environ.get("ANGREAL_SAGE_CPU_SECONDS", "3600"))
    _, hard = resource.getrlimit(resource.RLIMIT_CPU)
    if hard != resource.RLIM_INFINITY:
        seconds = min(seconds, hard)
    resource.setrlimit(resource.RLIMIT_CPU, (seconds, hard))


watch_client()
limit_cpu()

from sage.all import PolynomialRing, QQ  # noqa: E402
from sage.version import version  # noqa: E402

PROTOCOL = "angreal/0"
KIND = "ideal_membership"
FRAME_LIMIT = 1024 * 1024


def reply(message_type, identifier, **fields):
    encoded = json.dumps(
        {"protocol": PROTOCOL, "type": message_type, "id": identifier, **fields},
        ensure_ascii=True,
        separators=(",", ":"),
    ).encode("ascii")
    if len(encoded) + 1 > FRAME_LIMIT:
        raise OverflowError("response exceeds 1 MiB")
    sys.stdout.buffer.write(encoded + b"\n")
    sys.stdout.buffer.flush()


def integer(value, limit):
    if type(value) is not int or not 0 <= value <= limit:
        raise ValueError(f"expected an integer in [0, {limit}]")
    return value


def polynomial(raw, ring, variables):
    if not isinstance(raw, list):
        raise ValueError("expected a polynomial array")
    entries = {}
    previous = None
    for term in raw:
        if not isinstance(term, list) or len(term) != 2:
            raise ValueError("expected [coefficient, powers]")
        coefficient, powers = term
        if not isinstance(coefficient, str) or len(coefficient) > 4096:
            raise ValueError("expected a bounded rational string")
        value = QQ(coefficient)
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
            terms.append([str(coefficient), sparse])
    return sorted(terms, key=lambda term: term[1])


def membership(payload):
    if not isinstance(payload, dict):
        raise ValueError("expected an input object")
    count = integer(payload.get("variables"), 128)
    hypotheses = payload.get("hypotheses")
    if not isinstance(hypotheses, list) or len(hypotheses) > 64:
        raise ValueError("expected up to 64 hypotheses")
    # Always use the multivariate interface, even for scalar and univariate
    # problems, so `.dict()` and `.lift()` have a single representation.
    ring = PolynomialRing(QQ, max(1, count), "x", implementation="singular")
    generators = [polynomial(raw, ring, count) for raw in hypotheses]
    goal = polynomial(payload.get("goal"), ring, count)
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


def error(identifier, kind, code, message):
    reply("response", identifier, kind=kind, status="error", error={"code": code, "message": message[:512]})


def main():
    greeted = False
    while frame := sys.stdin.buffer.readline(FRAME_LIMIT + 1):
        if len(frame) > FRAME_LIMIT or not frame.endswith(b"\n"):
            return
        try:
            request = json.loads(frame.decode("utf-8"))
        except (UnicodeError, ValueError):
            return
        if not isinstance(request, dict) or request.get("protocol") != PROTOCOL:
            return
        identifier = request.get("id")
        if not isinstance(identifier, str):
            return
        if not greeted and request.get("type") == "hello":
            reply("hello_result", identifier, oracle={
                "name": "sage", "version": f"1+sage-{version}", "capabilities": [KIND],
            })
            greeted = True
            continue
        if not greeted or request.get("type") != "request" or not isinstance(request.get("kind"), str):
            return
        kind = request["kind"]
        if kind != KIND:
            error(identifier, kind, "unsupported", "unknown certificate kind")
            continue
        try:
            cofactors = membership(request.get("input"))
            if cofactors is None:
                reply("response", identifier, kind=kind, status="not_found")
            else:
                reply("response", identifier, kind=kind, status="ok", certificate={"cofactors": cofactors})
        except (ValueError, TypeError, ZeroDivisionError) as failure:
            error(identifier, kind, "invalid_input", str(failure))
        except OverflowError as failure:
            error(identifier, kind, "resource_limit", str(failure))
        except Exception as failure:
            error(identifier, kind, "internal", str(failure))


if __name__ == "__main__":
    main()
