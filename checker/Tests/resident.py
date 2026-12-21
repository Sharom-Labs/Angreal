"""Isolation and soundness tests for angreal-check.

    python3 -I Tests/resident.py PATH/TO/angreal-check

Needs only Lean core on LEAN_PATH (the checker adds the toolchain's own
library). Every request either must be accepted or must fail; nothing is
accepted by default.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile

CHECKER = sys.argv[1]

PLAIN = ""  # no header: imports Init
LEAN = "import Lean\n"
MODULE = "module\n\n"

# (name, header, body, expected ok[, expect])
CASES = [
    # Isolation: A defines foo; B cannot see it; A again does not clash.
    ("define foo", PLAIN, "theorem foo : 1 + 1 = 2 := rfl", True),
    ("foo is gone", PLAIN, "example : 1 + 1 = 2 := foo", False),
    ("define foo again", PLAIN, "theorem foo : 1 + 1 = 2 := rfl", True),
    ("instances do not leak (define)", PLAIN,
     "class C where x : Nat\ninstance : C := ⟨3⟩\ntheorem c : C.x = 3 := rfl", True),
    ("instances do not leak (use)", PLAIN, "class C where x : Nat\nexample : C.x = 3 := rfl", False),
    ("options do not leak (set)", PLAIN, "set_option maxRecDepth 1\n", True),
    ("options do not leak (use)", PLAIN, "theorem d : 2 ^ 10 = 1024 := by decide", True),
    # Soundness: each of these must fail.
    ("sorry", PLAIN, "theorem s : False := sorry", False),
    ("sorry in a helper", PLAIN,
     "theorem h : 1 = 2 := sorry\ntheorem g : 2 = 1 := h.symm", False),
    ("wrong proof", PLAIN, "theorem w : 1 + 1 = 3 := rfl", False),
    ("new axiom used", PLAIN, "axiom ax : False\ntheorem t : False := ax", False),
    ("new axiom unused", PLAIN, "axiom ax2 : 1 = 1", False),
    ("native_decide", PLAIN, "theorem n : 10 < 20 := by native_decide", False),
    ("simp proof", PLAIN,
     "theorem r : (10 < 20) = True := by simp", True),
    # The elaborator adds a false theorem without the kernel; replay rejects it.
    ("kernel skipped", LEAN,
     "open Lean in\nrun_cmd Lean.Elab.Command.liftCoreM do\n"
     "  withOptions (debug.skipKernelTC.set · true) do\n"
     "    addDecl (.thmDecl { name := `bad, levelParams := [], type := mkConst ``False,\n"
     "                        value := mkConst ``True.intro })\n"
     "theorem useBad : False := bad", False),
    ("kernel skipped by option", LEAN,
     "set_option debug.skipKernelTC true in\ntheorem k : (fun x : Nat => x) = id := rfl", True),
    ("Lean header still fine", LEAN, "theorem e : True := trivial", True),
    # The module system.
    ("module", MODULE, "public section\ntheorem m : True := trivial\nend", True),
    ("module sorry", MODULE, "public section\ntheorem ms : False := sorry\nend", False),
    # A private axiom whose written name is a standard axiom's.
    ("module private propext", MODULE,
     "axiom propext : False\ntheorem pp : False := propext", False),
    # Expected statements (`expect`): the kernel must accept the named theorem
    # as a proof of the expected type, elaborated without the file.
    ("expect: exact", PLAIN, "theorem e1 : ∀ n : Nat, n + 0 = n := fun n => rfl", True,
     [{"name": "e1", "type": "∀ n : Nat, n + 0 = n"}]),
    ("expect: definitionally equal", PLAIN, "theorem e2 : (fun n : Nat => n + 0 = n) 3 := rfl", True,
     [{"name": "e2", "type": "3 + 0 = 3"}]),
    ("expect: universe polymorphic", PLAIN, "theorem e3.{u} (α : Sort u) (a : α) : a = a := rfl", True,
     [{"name": "e3", "type": "∀ (α : Sort _) (a : α), a = a"}]),
    ("expect: private module theorem", MODULE, "theorem e4 : True := trivial", True,
     [{"name": "e4", "type": "True"}]),
    ("expect: weaker statement", PLAIN, "theorem e5 : 0 + 0 = 0 := rfl", False,
     [{"name": "e5", "type": "∀ n : Nat, n + 0 = n"}]),
    ("expect: right statement, other name", PLAIN,
     "theorem other : ∀ n : Nat, n + 0 = n := fun n => rfl", False,
     [{"name": "e6", "type": "∀ n : Nat, n + 0 = n"}]),
    ("expect: only a def", PLAIN, "def e7 : ∀ n : Nat, n + 0 = n := fun n => rfl", False,
     [{"name": "e7", "type": "∀ n : Nat, n + 0 = n"}]),
    ("expect: an imported theorem is not added", PLAIN, "", False,
     [{"name": "Nat.add_zero", "type": "∀ n : Nat, n + 0 = n"}]),
    ("expect: the file cannot define the expected type", PLAIN,
     "def MyClaim : Prop := True\ntheorem e8 : MyClaim := trivial", False,
     [{"name": "e8", "type": "MyClaim"}]),
    ("expect: the file cannot change instances", PLAIN,
     "instance (priority := high) weird : Add Nat := ⟨fun _ _ => 0⟩\n"
     "theorem e9 : (1 : Nat) + 1 = 0 := rfl", False,
     [{"name": "e9", "type": "(1 : Nat) + 1 = 0"}]),
    ("expect: one of two fails", PLAIN,
     "theorem e10 : True := trivial\ntheorem e11 : 1 = 1 := rfl", False,
     [{"name": "e10", "type": "True"}, {"name": "e11", "type": "2 = 2"}]),
    ("expect: type does not parse", PLAIN, "theorem e12 : True := trivial", False,
     [{"name": "e12", "type": "∀ ∀"}]),
    ("expect: malformed", PLAIN, "theorem e13 : True := trivial", False,
     [{"name": "e13"}]),
    # Printing does not corrupt the protocol.
    ("printing", PLAIN, '#eval IO.println "hello"\ntheorem p : True := trivial', True),
]


def main() -> int:
    # A module of our own, to rebuild under a running worker.
    scratch = tempfile.mkdtemp(prefix="angreal-check-test-")

    def build_mine(value):
        with open(os.path.join(scratch, "Mine.lean"), "w") as f:
            f.write(f"def mineValue : Nat := {value}\n")
        subprocess.run(["lean", "-R", scratch, "-o", os.path.join(scratch, "Mine.olean"),
                        os.path.join(scratch, "Mine.lean")], check=True)

    build_mine(1)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [scratch, env.get("LEAN_PATH")]))
    proc = subprocess.Popen([CHECKER], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            text=True, encoding="utf-8", env=env)

    def ask(request):
        proc.stdin.write(json.dumps(request) + "\n")
        proc.stdin.flush()
        return json.loads(proc.stdout.readline())

    failed = 0
    previous_header = None
    for i, (name, header, body, expected, *expect) in enumerate(CASES):
        request = {"id": str(i), "text": header + body}
        if expect:
            request["expect"] = expect[0]
        r = ask(request)
        reloaded = "import_ms" in r
        problems = []
        if r.get("id") != str(i):
            problems.append(f"id {r.get('id')!r}")
        if r.get("ok") != expected:
            problems.append(f"ok={r.get('ok')}")
        if (header != previous_header) != reloaded:
            problems.append(f"reloaded={reloaded}")
        previous_header = header
        status = "pass" if not problems else "FAIL " + ", ".join(problems)
        print(f"{status:6} {name}: failures={r.get('failures')}")
        if problems:
            failed += 1
            print(json.dumps(r, indent=1, ensure_ascii=False))

    # The supervisor survives a worker that exits or runs too long.
    r = ask({"id": "exit", "text": "#eval (IO.Process.exit 3 : IO Unit)"})
    ok = r.get("ok") is False and "exited" in r["failures"][0]
    print(("pass  " if ok else "FAIL  ") + f" worker exit: {r.get('failures')}")
    failed += not ok
    r = ask({"id": "slow", "timeout_ms": 3000,
             "text": "#eval (IO.sleep 20000 : IO Unit)"})
    ok = r.get("ok") is False and "time limit" in r["failures"][0]
    print(("pass  " if ok else "FAIL  ") + f" time limit: {r.get('failures')}")
    failed += not ok
    r = ask({"id": "after", "text": "theorem z : 0 = 0 := rfl"})
    ok = r.get("ok") is True and "import_ms" in r
    print(("pass  " if ok else "FAIL  ") + " fresh worker after a failure")
    failed += not ok
    r = ask({"id": "bad"} | {"text": None})
    ok = r.get("ok") is False
    print(("pass  " if ok else "FAIL  ") + f" malformed request: {r.get('failures')}")
    failed += not ok

    # A rebuilt import is a different environment: never check against the old one.
    mine = "import Mine\ntheorem m1 : mineValue = 1 := rfl"
    first = ask({"id": "mine", "text": mine})
    again = ask({"id": "mine", "text": mine})
    build_mine(2)
    rebuilt = ask({"id": "mine", "text": mine})
    ok = (first.get("ok") is True and "import_ms" in first and "import_ms" not in again
          and rebuilt.get("ok") is False and "import_ms" in rebuilt)
    print(("pass  " if ok else "FAIL  ") + f" rebuilt import: {rebuilt.get('failures')}")
    failed += not ok
    checks = 5

    proc.stdin.close()
    proc.wait(timeout=30)
    shutil.rmtree(scratch, ignore_errors=True)
    print(f"{len(CASES) + checks - failed} passed, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
