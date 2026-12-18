#!/usr/bin/env python3
"""A persistent fixture: the exponent in the client's goal selects the response."""

import json
import os
import signal
import sys
import time

expected_cwd = os.getenv("ANGREAL_FIXTURE_CWD")
if expected_cwd and os.getcwd() != expected_cwd:
    sys.exit("fixture was launched outside the goal's workspace")

for line in sys.stdin:
    request = json.loads(line)
    reply = {"protocol": "angreal/0", "id": request["id"]}
    if request["type"] == "hello":
        reply.update(type="hello_result", oracle={
            "name": "fixture", "version": os.getenv("ANGREAL_FIXTURE_VERSION", "1"),
            "capabilities": ["ideal_membership"],
        })
    else:
        if request["input"]["goal"] == [["1", []]]:
            reply.update(type="response", kind=request["kind"], status="ok",
                         certificate={"cofactors": [[["1", []]], []]})
            print(json.dumps(reply), flush=True)
            continue
        exponent = request["input"]["goal"][0][1][0][1]
        if os.getenv("ANGREAL_FIXTURE_LOG"):
            with open(os.environ["ANGREAL_FIXTURE_LOG"], "a") as log:
                print(os.getpid(), exponent, request["id"], file=log)
        if exponent == 4:
            print("not a JSON object", flush=True)
            continue
        if exponent == 5:
            sys.exit(17)
        if exponent == 6:
            signal.signal(signal.SIGTERM, signal.SIG_IGN)
            while True:
                time.sleep(60)
        reply.update(type="response", kind=request["kind"], status="ok")
        if os.getenv("ANGREAL_FIXTURE_INVALID_CERTIFICATE"):
            reply.update(certificate={"cofactors": [[["2", []]]]})
        elif exponent == 16:
            reply.update(certificate={"cofactors": [[["1/2", [[0, 15]]]]]})
        elif exponent == 7:
            reply.update(status="error", error={"code": "resource_limit", "message": "fixture exhausted"})
        elif exponent == 8:
            reply.update(status="not_found")
        elif exponent == 9:
            reply.update(id="another-request", certificate={"cofactors": [[]]})
        elif exponent == 10:
            reply.update(certificate={"cofactors": []})
        elif exponent == 3:
            reply.update(certificate={"cofactors": [[["1", []]]]})
        elif exponent == 13:
            # Parsing and printing a long numeral is quadratic and not cancellable.
            reply.update(certificate={"cofactors": [[["7" * 5000, [[0, 12]]]]]})
        elif exponent == 14:
            # Lean's JSON parser would expand this unknown field to 100000 digits.
            reply.update(certificate={"cofactors": [[["1", [[0, 13]]]]]})
            print(json.dumps(reply)[:-1] + ',"padding":1e100000}', flush=True)
            continue
        elif exponent == 15:
            # Put the second atom, which does not elaborate on its own, on a
            # hypothesis that contributes nothing to the sum.
            reply.update(certificate={"cofactors": [[["1", [[0, 14]]]], [["1", [[1, 1]]]]]})
        elif exponent == 11:
            # A valid JSON prefix is not a complete response frame.
            sys.stdout.write(json.dumps(reply))
            sys.stdout.flush()
            sys.exit(0)
        else:
            reply.update(certificate={"cofactors": [[["1", [[0, exponent - 1]]]]]})
    print(json.dumps(reply), flush=True)
