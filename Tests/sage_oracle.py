"""Exercise the bundled Sage oracle as a client, including OS-level limits."""

import json
import os
from pathlib import Path
import random
import shutil
import select
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
SAGE = shutil.which("sage")
assert SAGE is not None, "install SageMath and put sage on PATH"
SCRIPT = ROOT / "oracles/sage/oracle.py"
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

HELLO = {"protocol": "angreal/0", "type": "hello", "id": "0"}
REQUEST = {"protocol": "angreal/0", "type": "request", "id": "1", "kind": "ideal_membership"}
HARD = {**REQUEST, "input": {"variables": VARIABLES,
                            "hypotheses": [encode(g) for g in generators], "goal": encode(goal)}}
X = [["1", [[0, 1]]]]
EASY = {**REQUEST, "id": "easy", "input": {"variables": 1, "hypotheses": [X], "goal": X}}


def start(**environment):
    # Keep the resource-limit cases independent of local configuration.
    env = {k: v for k, v in os.environ.items() if not k.startswith("ANGREAL_SAGE_")}
    return subprocess.Popen(
        [SAGE, "-python", str(SCRIPT)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, start_new_session=True, env={**env, **environment},
    )


def send(oracle, message):
    oracle.stdin.write(json.dumps(message, ensure_ascii=False).encode() + b"\n")
    oracle.stdin.flush()


def receive(oracle):
    assert select.select([oracle.stdout], [], [], 25)[0], "Sage oracle did not reply"
    return json.loads(oracle.stdout.readline())


def hello(oracle):
    send(oracle, HELLO)
    assert receive(oracle)["oracle"]["name"] == "sage"


def limit(oracle, message, reason):
    send(oracle, message)
    answer = receive(oracle)
    assert answer["id"] == message["id"] and answer["kind"] == message["kind"], answer
    assert answer["status"] == "error" and answer["error"]["code"] == "resource_limit", answer
    assert reason in answer["error"]["message"], answer


def stop(oracle):
    try:
        os.killpg(oracle.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    oracle.wait(timeout=10)


oracle = start()
try:
    hello(oracle)
    send(oracle, HARD)
    time.sleep(3)
    assert oracle.poll() is None and not select.select([oracle.stdout], [], [], 0)[0], \
        "the request finished too quickly to test cancellation"
    oracle.stdin.close()
    assert oracle.wait(timeout=5) == 0
    # The worker is reaped before the session exits, not left running with the parent gone.
    try:
        os.killpg(oracle.pid, 0)
    except ProcessLookupError:
        pass
    else:
        raise AssertionError("the Sage process group survived client EOF")
finally:
    stop(oracle)

for env, reason in [(dict(ANGREAL_SAGE_CPU_SECONDS="3"), "CPU deadline"),
                    (dict(ANGREAL_SAGE_WALL_SECONDS="5"), "wall deadline")]:
    oracle = start(**env)
    try:
        hello(oracle)
        limit(oracle, HARD, reason)
        # In particular, a request after a CPU-limit error gets a fresh CPU allowance.
        for index in range(3):
            request = {**EASY, "id": f"easy-{index}"}
            send(oracle, request)
            answer = receive(oracle)
            assert answer["id"] == request["id"] and answer["status"] == "ok", answer
    finally:
        stop(oracle)

oracle = start(ANGREAL_SAGE_MEMORY_MIB="8")
try:
    hello(oracle)
    limit(oracle, EASY, "RSS exceeded")
    limit(oracle, {**EASY, "id": "still-responsive"}, "RSS exceeded")
finally:
    stop(oracle)

oracle = start(ANGREAL_SAGE_CPU_SECONDS="not-a-limit")
try:
    send(oracle, HELLO)
    answer = receive(oracle)
    assert answer["type"] == "hello_result" and answer["id"] == "0", answer
    assert "ANGREAL_SAGE_CPU_SECONDS must be a positive integer" in answer["error"]["message"]
    assert oracle.wait(timeout=5) == 0
finally:
    stop(oracle)

# Malformed JSON is a clean protocol failure, not a Python traceback.
for malformed in [b"[" * 300_000 + b"]" * 300_000 + b"\n",
                  *(b'{"protocol":"angreal/0","type":"hello","id":"0","extra":' +
                    constant + b'}\n' for constant in (b"NaN", b"Infinity", b"-Infinity"))]:
    oracle = start()
    try:
        stdout, stderr = oracle.communicate(malformed, timeout=10)
        assert oracle.returncode == 0 and not stdout and not stderr, (oracle.returncode, stderr)
    finally:
        stop(oracle)

# Escaped-output expansion can make an echo too large even when the input
# fits in one frame. Both handshake and request diagnostics must stay bounded.
for message in (HELLO, EASY):
    oracle = start()
    try:
        if message is EASY:
            hello(oracle)
        send(oracle, {**message, "id": "é" * 265_000})
        answer = receive(oracle)
        assert answer["id"] == "" and answer["error"]["code"] == "resource_limit", answer
        if message is EASY:
            assert answer["kind"] == ""
        assert oracle.wait(timeout=5) == 0 and not oracle.stderr.read()
    finally:
        stop(oracle)

oracle = start()
try:
    hello(oracle)
    # Both input coefficients fit individually and are coprime, but their
    # ratio cannot fit in a v0 certificate coefficient string.
    goal = [["1" + "0" * 3000, [[0, 1]]]]
    generator = [["1" + "0" * 2999 + "1", [[0, 1]]]]
    limit(oracle, {**REQUEST, "input": {"variables": 1, "hypotheses": [generator], "goal": goal}},
          "coefficient exceeds 4096")
    send(oracle, EASY)
    assert receive(oracle)["status"] == "ok"
finally:
    stop(oracle)

# Write like a native library (fd 1, not sys.stdout) while a protocol stream
# is open. The diagnostic must not become part of the JSON stream.
probe = f"""
import os, runpy
namespace = runpy.run_path({str(SCRIPT)!r})
with namespace['protocol_output']() as output:
    os.write(1, b'native warning\\n')
    namespace['reply'](output, 'hello_result', '0')
"""
result = subprocess.run([sys.executable, "-c", probe], capture_output=True, timeout=10, check=True)
assert json.loads(result.stdout)["type"] == "hello_result" and result.stderr == b"native warning\n"

print("Sage oracle checks passed (request limits, EOF, JSON, output bounds, descriptor isolation).")
