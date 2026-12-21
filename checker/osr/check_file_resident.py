#!/usr/bin/env python3
"""Check one Lean file through a resident angreal-check (PROPOSAL, for OSR's scripts/).

    python3 scripts/check_file_resident.py FILE [--lenient]
    python3 scripts/check_file_resident.py --stop

Like `check_file.py`, but the imports stay loaded between runs: the first run for a header pays
the import (Mathlib and OSR modules, several seconds), later runs only the file's own checking.
A background server per project keeps one `angreal-check` process and stops after
ANGREAL_CHECK_IDLE seconds without a request (default 900), releasing its memory (about 3 GB).
A different header, or a rebuilt imported module, starts a fresh worker.

The file is accepted only if Lean reports no error, the kernel accepts every declaration again,
and nothing uses `sorry`, `native_decide` or a new axiom; the exit status is 0 only then.
`--lenient` exits like `lean` instead: 1 only for errors (and kernel rejections); the other
findings are printed as warnings.

The checker is `angreal-check` on PATH, or ANGREAL_CHECK. When this script sits next to
`check_file.py`, it first builds the file's imports with Lake if they are stale, as that does.
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import tomllib
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
IDLE = float(os.environ.get("ANGREAL_CHECK_IDLE", "900"))


def project_root(file: Path) -> Path:
    """The Lake project holding `file`, else the one holding the working directory."""
    cwd = Path.cwd()
    for d in [file.parent, *file.parents, cwd, *cwd.parents]:
        if (d / "lakefile.toml").exists() or (d / "lakefile.lean").exists():
            return d
    sys.exit(f"check-file: no Lake project above {file} or the working directory")


def options(root: Path) -> list[str]:
    path = root / "lakefile.toml"
    if not path.exists():
        return []
    config = tomllib.loads(path.read_text(encoding="utf-8"))
    out = []
    for k, v in config.get("leanOptions", {}).items():
        out += ["-D", f"weak.{k}={str(v).lower() if isinstance(v, bool) else v}"]
    return out


def lean_path(root: Path) -> str:
    return subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=root, check=True,
                          capture_output=True, text=True).stdout.strip()


def prepare(file: Path) -> int:
    """Build the file's stale imports first, when `check_file.py` is beside this script."""
    if not (HERE / "check_file.py").exists():
        return 0
    sys.path.insert(0, str(HERE))
    import check_file  # noqa: PLC0415
    mods = check_file.sources()
    deps = check_file.closure(file, mods)
    try:
        known = json.loads(check_file.STAMPS.read_text())
    except (OSError, ValueError):
        known = {}
    if not check_file.stale(deps, mods, known):
        return 0
    print("check-file: building the file's imports with Lake", flush=True)
    imports = [i for i in check_file.imports_of(file) if i in mods]
    rc = subprocess.run(["lake", "build", *imports], cwd=check_file.ROOT).returncode
    if rc == 0:
        known.update({str(mods[m]): check_file.stamp(mods[m]) for m in deps})
        check_file.STAMPS.write_text(json.dumps(known))
    return rc


def socket_path(root: Path) -> str:
    key = hashlib.sha256(str(root).encode()).hexdigest()[:16]
    return os.path.join(tempfile.gettempdir(), f"angreal-check-{key}.sock")


def serve(root: Path, sock_path: str) -> None:
    """Hold one angreal-check for `root`; answer one request per connection."""
    checker = os.environ.get("ANGREAL_CHECK") or shutil.which("angreal-check")
    if not checker:
        sys.exit("check-file: angreal-check is not on PATH (or set ANGREAL_CHECK)")
    env = {**os.environ, "LEAN_PATH": lean_path(root)}
    proc = None
    server = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    try:
        os.unlink(sock_path)
    except FileNotFoundError:
        pass
    server.bind(sock_path)
    server.listen()
    server.settimeout(IDLE)
    try:
        while True:
            try:
                conn, _ = server.accept()
            except TimeoutError:
                break
            with conn, conn.makefile("rw", encoding="utf-8") as stream:
                line = stream.readline()
                if line.strip() == '"stop"':
                    break
                if proc is None or proc.poll() is not None:
                    proc = subprocess.Popen([checker, *options(root)], cwd=root, env=env,
                                            stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                            text=True, encoding="utf-8")
                proc.stdin.write(line)
                proc.stdin.flush()
                stream.write(proc.stdout.readline())
                stream.flush()
    finally:
        server.close()
        try:
            os.unlink(sock_path)
        except FileNotFoundError:
            pass
        if proc is not None:
            proc.stdin.close()
            proc.wait()


def ask(sock_path: str, request) -> str | None:
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    try:
        s.connect(sock_path)
    except OSError:
        return None
    with s, s.makefile("rw", encoding="utf-8") as stream:
        stream.write(json.dumps(request) + "\n")
        stream.flush()
        return stream.readline()


def main(argv: list[str]) -> int:
    if argv[:1] == ["--serve"]:
        serve(Path(argv[1]), argv[2])
        return 0
    if argv == ["--stop"]:
        root = project_root(Path.cwd())
        ask(socket_path(root), "stop")
        return 0
    lenient = "--lenient" in argv
    args = [a for a in argv if a != "--lenient"]
    if len(args) != 1 or args[0].startswith("-"):
        print(__doc__, file=sys.stderr)
        return 2
    file = Path(args[0]).resolve()
    if not file.is_file():
        print(f"check-file: no such file: {args[0]}", file=sys.stderr)
        return 2
    rc = prepare(file)
    if rc:
        return rc
    root = project_root(file)
    sock = socket_path(root)
    request = {"id": "check-file", "path": str(file)}
    reply = ask(sock, request)
    if reply is None:
        subprocess.Popen([sys.executable, "-B", __file__, "--serve", str(root), sock],
                         start_new_session=True, stdin=subprocess.DEVNULL,
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(200):
            time.sleep(0.05)
            reply = ask(sock, request)
            if reply is not None:
                break
    if not reply:
        print("check-file: the resident checker did not answer", file=sys.stderr)
        return 1
    r = json.loads(reply)
    shown = os.path.relpath(file)
    if shown.startswith(".."):
        shown = str(file)
    for m in r.get("messages", []):
        print(f"{shown}:{m['line']}:{m['column']}: {m['severity']}: {m['text']}")
    errors = any(m["severity"] == "error" for m in r.get("messages", []))
    rejected = False
    for f in r.get("failures", []):
        if f == "Lean reported errors":
            continue
        hard = f.startswith("kernel replay failed") or "time limit" in f or "worker" in f
        rejected |= hard
        print(f"{shown}: {'error' if hard or not lenient else 'warning'}: {f}")
    if lenient:
        return 1 if errors or rejected else 0
    return 0 if r.get("ok") else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
