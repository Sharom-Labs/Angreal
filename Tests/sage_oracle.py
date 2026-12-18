"""The bundled Sage oracle must stop when its client goes away mid-request."""

import json
import os
from pathlib import Path
import random
import select
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parent.parent
SAGE = "/usr/local/bin/sage"
VARIABLES = 6


def multiply(a, b):
    product = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            monomial = tuple(x + y for x, y in zip(ma, mb))
            product[monomial] = product.get(monomial, 0) + ca * cb
    return {m: c for m, c in product.items() if c}


def add(a, b):
    total = dict(a)
    for m, c in b.items():
        total[m] = total.get(m, 0) + c
    return {m: c for m, c in total.items() if c}


def encode(polynomial):
    terms = [[str(c), [[i, e] for i, e in enumerate(m) if e]] for m, c in polynomial.items()]
    return sorted(terms, key=lambda term: term[1])


def variable_power(index, exponent):
    return tuple(exponent if i == index else 0 for i in range(VARIABLES))


# Dense random generators make Singular's lift run for minutes.
random.seed(1)
generators = []
for _ in range(5):
    polynomial = {}
    for i in range(VARIABLES):
        for j in range(2):
            m = tuple(a + b for a, b in zip(variable_power(i, random.randint(0, 3)),
                                            variable_power((i + j) % VARIABLES, random.randint(0, 3))))
            polynomial = add(polynomial, {m: random.randint(-9, 9)})
    generators.append(polynomial)
goal = {}
for k, g in enumerate(generators):
    goal = add(goal, multiply(g, {variable_power(k, 2): 1}))

oracle = subprocess.Popen(
    [SAGE, "-python", str(ROOT / "oracles/sage/oracle.py")],
    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
    start_new_session=True,
)
try:
    oracle.stdin.write(b'{"protocol":"angreal/0","type":"hello","id":"0"}\n')
    oracle.stdin.flush()
    assert json.loads(oracle.stdout.readline())["type"] == "hello_result"
    request = {"protocol": "angreal/0", "type": "request", "id": "1", "kind": "ideal_membership",
               "input": {"variables": VARIABLES, "hypotheses": [encode(g) for g in generators],
                         "goal": encode(goal)}}
    oracle.stdin.write(json.dumps(request).encode() + b"\n")
    oracle.stdin.flush()
    time.sleep(3)
    assert oracle.poll() is None and not select.select([oracle.stdout], [], [], 0)[0], \
        "the request finished too quickly to test cancellation"
    # The client goes away: its end of the oracle's stdin closes.
    oracle.stdin.close()
    deadline = time.monotonic() + 10
    while oracle.poll() is None and time.monotonic() < deadline:
        time.sleep(0.1)
    assert oracle.poll() is not None, "the oracle kept computing after its client went away"
finally:
    try:
        os.killpg(oracle.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    oracle.wait()

print("Sage oracle check passed (stops computing when stdin closes).")
