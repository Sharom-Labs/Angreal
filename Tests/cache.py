"""Exercise reuse and disk caching in a fresh project, with no Sage dependency."""

import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent

with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temporary:
    project = Path(temporary)
    log = project / "requests"
    fixture = ROOT / "Tests/fake_oracle.py"
    code = project / "Cache.lean"
    code.write_text(f"""module
import Angreal
import Mathlib.Algebra.Field.Rat
set_option angreal.oracle "fixture"
set_option angreal.oracleCommand {json.dumps(str(fixture))}
example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]
example (y : ℚ) (hy : y = 0) : y ^ 2 = 0 := by angreal only [hy]
example (x : ℚ) (h : x = 0) : x ^ 12 = 0 := by angreal only [h]
""")

    def run(version, succeeds=True):
        result = subprocess.run(
            ["lean", code.name], cwd=project,
            env={**os.environ, "ANGREAL_FIXTURE_LOG": str(log), "ANGREAL_FIXTURE_VERSION": version},
            capture_output=True, text=True, timeout=90,
        )
        if succeeds:
            assert result.returncode == 0, result.stdout + result.stderr
        else:
            assert result.returncode != 0, result.stdout + result.stderr
            assert "Lean rejected the oracle certificate" in result.stdout, result.stdout + result.stderr

    def requests():
        return [line.split() for line in log.read_text().splitlines()]

    run("first")
    first = requests()
    assert len(first) == 2 and first[0][0] == first[1][0], first
    assert [row[1:] for row in first] == [["2", "1"], ["12", "2"]], first
    run("first")
    assert requests() == first, requests()
    run("second")
    assert len(requests()) == 4, requests()
    cache = list((project / ".lake/angreal").glob("*.json"))
    assert len(cache) == 4, cache
    # Syntactically valid, but not a certificate. Lean rejects the replay, drops
    # the entry, and asks the oracle once per key.
    for path in cache:
        entry = json.loads(path.read_text())
        entry["certificate"] = {"cofactors": [[["1", []]]]}
        path.write_text(json.dumps(entry))
    run("second")
    assert len(requests()) == 6, requests()
    repaired = [json.loads(path.read_text())["certificate"] for path in cache]
    assert sum(c != {"cofactors": [[["1", []]]]} for c in repaired) == 2, repaired

print("Cache checks passed (session reuse, disk hit, version miss, rejected entry refetched).")

with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temporary:
    project = Path(temporary)
    log = project / "requests"
    fixture = ROOT / "Tests/fake_oracle.py"
    result = subprocess.run(
        ["lean", f"-Dangreal.oracleCommand={fixture}", str(ROOT / "Tests/Cancellation.lean")],
        cwd=project, env={**os.environ, "ANGREAL_FIXTURE_LOG": str(log)},
        capture_output=True, text=True, timeout=90,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    cancelled, restarted = [line.split() for line in log.read_text().splitlines()]
    assert cancelled[1:] == ["6", "1"] and restarted[1:] == ["2", "1"]
    assert cancelled[0] != restarted[0], (cancelled, restarted)
    try:
        os.kill(int(cancelled[0]), 0)
    except ProcessLookupError:
        pass
    else:
        raise AssertionError("the cancelled oracle was not terminated")

print("Cancellation check passed (active request interrupted, hung child killed, session restarted).")
