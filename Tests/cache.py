"""Exercise reuse and disk caching in a fresh project, with no Sage dependency."""

import json
import os
import shutil
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent

with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temporary:
    project = Path(temporary)
    log = project / "requests"
    fixture = ROOT / "Tests/fake_oracle.py"
    # Its own Lake project, elaborated from another working directory: the cache
    # belongs to the project that owns the file.
    (project / "lakefile.toml").write_text('name = "cache_test"\n')
    elsewhere = project / "elsewhere"
    elsewhere.mkdir()
    code = project / "Cache.lean"
    code.write_text(f"""module
import Angreal
import Mathlib.Algebra.Field.Rat
set_option angreal.oracle "fixture"
example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]
example (y : ℚ) (hy : y = 0) : y ^ 2 = 0 := by angreal only [hy]
example (x : ℚ) (h : x = 0) : x ^ 12 = 0 := by angreal only [h]
""")

    def run(version, command=fixture, *, bad_certificate=False, error=None):
        result = subprocess.run(
            ["lean", f"-Dangreal.oracleCommand={command}", str(code)], cwd=elsewhere,
            env={**os.environ, "ANGREAL_FIXTURE_LOG": str(log), "ANGREAL_FIXTURE_VERSION": version,
                 "ANGREAL_FIXTURE_CWD": str(project.resolve()),
                 "ANGREAL_FIXTURE_INVALID_CERTIFICATE": "1" if bad_certificate else ""},
            capture_output=True, text=True, timeout=90,
        )
        if error:
            assert result.returncode != 0 and error in result.stdout, result
        else:
            assert result.returncode == 0, result.stdout + result.stderr

    def requests():
        return [line.split() for line in log.read_text().splitlines()]

    directory = project / ".lake/angreal"
    directory.mkdir(parents=True)
    stale, recent = (directory / name for name in ("tmp-abandoned", "tmp-live"))
    for temporary in (stale, recent):
        temporary.write_text("partial write")
    old = time.time() - 2 * 24 * 60 * 60
    os.utime(stale, (old, old))
    run("first")
    assert not stale.exists() and recent.read_text() == "partial write"
    assert list(directory.glob("tmp-*")) == [recent]
    first = requests()
    assert len(first) == 2 and first[0][0] == first[1][0], first
    assert [row[1:] for row in first] == [["2", "1"], ["12", "2"]], first
    run("first")
    assert requests() == first, requests()
    # A fully cached file needs no oracle: this executable does not exist.
    run("second", command=project / "missing-oracle")
    assert requests() == first, requests()
    cache = list((project / ".lake/angreal").glob("*.json"))
    assert len(cache) == 2, cache
    assert not (elsewhere / ".lake").exists()
    assert all(json.loads(path.read_text())["version"] == "first" for path in cache), cache
    # Syntactically valid, but not a certificate. On a failed refetch, the
    # reader must not delete the shared path (it may now hold a newer entry).
    wrong = {"cofactors": [[["1", []]]]}
    for path in cache:
        entry = json.loads(path.read_text())
        entry["certificate"] = wrong
        path.write_text(json.dumps(entry))
    snapshots = {path: path.read_bytes() for path in cache}
    run("second", bad_certificate=True, error="Lean rejected the oracle certificate")
    assert {path: path.read_bytes() for path in cache} == snapshots
    assert len(requests()) == 5, requests()
    run("second")
    assert len(requests()) == 7, requests()
    for path in cache:
        entry = json.loads(path.read_text())
        assert entry["certificate"] != wrong and entry["version"] == "second", entry

    # Both carriers send the same polynomial shape, but 1/2 is only usable
    # in the rational replay. The integer failure must leave the Q hit intact.
    prefix = """module
import Angreal
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Int.Defs
set_option angreal.oracle "fixture"
"""
    rational = "example (x : ℚ) (h : 2*x = 0) : x ^ 16 = 0 := by angreal only [h]\n"
    integer = rational.replace("ℚ", "ℤ")
    code.write_text(prefix + rational)
    run("rational")
    before = requests()
    code.write_text(prefix + integer)
    run("integer", error="Lean rejected the oracle certificate")
    assert len(requests()) == len(before) + 1, requests()
    code.write_text(prefix + rational)
    run("offline", command=project / "missing-oracle")

    # A hit obtained for an equality can supply an existential witness:
    # same ideal query, but a different proof must be constructed offline.
    code.write_text(prefix + "example (x : ℚ) : 2*x ∣ x ^ 16 := by angreal\n")
    run("offline", command=project / "missing-oracle")

    # Make publishing fail without making the directory unwritable (this
    # also works for a privileged test runner). The proof doesn't depend on
    # publishing, and the failed rename must not leave a temporary behind.
    for path in cache:
        path.unlink()
        path.mkdir()
    code.write_text(prefix + rational.replace("2*x", "x").replace("16", "2"))
    run("rename-blocked")
    assert list(directory.glob("tmp-*")) == [recent]
    assert all(path.is_dir() for path in cache)


with tempfile.TemporaryDirectory() as temporary:
    outside = Path(temporary)
    code = outside / "Outside.lean"
    code.write_text("""module
import Angreal
import Mathlib.Algebra.Field.Rat
set_option angreal.oracle "fixture"
example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]
""")
    result = subprocess.run(
        ["lean", f"-Dangreal.oracleCommand={ROOT / 'Tests/fake_oracle.py'}", str(code)],
        cwd=outside, capture_output=True, text=True, timeout=90,
    )
    assert result.returncode != 0 and "no Lake workspace" in result.stdout, result
    assert not (outside / ".lake").exists()

print("Cache checks passed (session reuse, disk hit without an oracle, rejected entry refetched).")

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

# No Verin or Sage on PATH: report the missing default before spawning.
lean = shutil.which("lean")
result = subprocess.run([lean, str(ROOT / "Tests/Verin.lean")], cwd=ROOT,
                        env={**os.environ, "PATH": ""}, capture_output=True, text=True, timeout=90)
assert result.returncode != 0 and "verin-oracle not found on PATH" in result.stdout, result
assert "angreal.oracleCommand" in result.stdout, result

if shutil.which("sage"):
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temporary:
        # The bundled Sage oracle is found from the Angreal package, not from the
        # working directory or the project.
        project = Path(temporary)
        (project / "lakefile.toml").write_text('name = "sage_test"\n')
        code = project / "Sage.lean"
        code.write_text("""module
import Angreal
import Mathlib.Algebra.Field.Rat
set_option angreal.oracle "sage"
set_option angreal.cache false
example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]
""")
        result = subprocess.run(["lean", str(code)], cwd=project, capture_output=True, text=True, timeout=120)
        assert result.returncode == 0, result.stdout + result.stderr
    print("Bundled Sage oracle found from the package.")
