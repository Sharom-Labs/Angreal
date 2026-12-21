"""Compare angreal-check with one plain `lean` run per file.

    python3 -I Tests/bench.py CHECKER PROJECT FILE... [--repeat N] [--lean-runs N] [-D k=v ...]

Runs in PROJECT with its `lake env` LEAN_PATH. For each file: plain `lean`
wall time (fastest of --lean-runs) and peak memory (`/usr/bin/time -l`, macOS), then the checker: the
first request for the file's header (import included) and N more requests of
the same file, with the worker's resident memory after them. Files with the
same header share a worker, as they would in use.
"""
import json
import os
import re
import statistics
import subprocess
import sys
import time


def args():
    a = sys.argv[1:]
    repeat, lean_runs, options, files = 5, 2, [], []
    while a:
        x = a.pop(0)
        if x == "--repeat":
            repeat = int(a.pop(0))
        elif x == "--lean-runs":
            lean_runs = int(a.pop(0))
        elif x == "-D":
            options += ["-D", a.pop(0)]
        else:
            files.append(x)
    return files[0], files[1], files[2:], repeat, lean_runs, options


def rss_mib(pid):
    out = subprocess.run(["ps", "-o", "rss=", "-p", str(pid)], capture_output=True, text=True)
    return int(out.stdout.strip() or 0) / 1024


def main():
    checker, project, files, repeat, lean_runs, options = args()
    env = dict(os.environ)
    env["LEAN_PATH"] = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=project,
                                      capture_output=True, text=True, check=True).stdout.strip()
    rows = []
    for f in files:
        walls, peaks = [], []
        for _ in range(lean_runs):
            t = time.monotonic()
            r = subprocess.run(["/usr/bin/time", "-l", "lean", *options, f], cwd=project,
                               env=env, capture_output=True, text=True)
            walls.append(time.monotonic() - t)
            peaks.append(int(re.search(r"(\d+)\s+maximum resident set size",
                                       r.stderr).group(1)) / 2**20)
        wall, peak = min(walls), max(peaks)
        rows.append({"file": os.path.basename(f), "lean_s": wall, "lean_mib": peak,
                     "lean_rc": r.returncode})
        print(f"lean {f}: {wall:.2f} s, {peak:.0f} MiB, rc {r.returncode}", flush=True)

    proc = subprocess.Popen([checker, *options], cwd=project, env=env, stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE, text=True, encoding="utf-8")

    def ask(path):
        t = time.monotonic()
        proc.stdin.write(json.dumps({"id": path, "path": path}) + "\n")
        proc.stdin.flush()
        r = json.loads(proc.stdout.readline())
        return r, time.monotonic() - t

    def worker_pid():
        out = subprocess.run(["pgrep", "-P", str(proc.pid)], capture_output=True, text=True)
        return int(out.stdout.split()[0])

    for row, f in zip(rows, files):
        first, first_s = ask(os.path.abspath(os.path.join(project, f)))
        times = []
        for _ in range(repeat):
            r, s = ask(os.path.abspath(os.path.join(project, f)))
            assert r["ok"] == first["ok"], r
            times.append(s)
        row.update(ok=first["ok"], first_s=first_s, import_s=first.get("import_ms", 0) / 1000,
                   steady_s=statistics.median(times), steady_min_s=min(times),
                   replay_s=r["replay_ms"] / 1000, worker_mib=rss_mib(worker_pid()),
                   failures=first["failures"])
        print(json.dumps(row), flush=True)
    proc.stdin.close()
    proc.wait(timeout=60)
    print("| File | plain lean | lean peak | first request (import) | steady | speed-up | worker RSS | ok |")
    print("|---|---:|---:|---:|---:|---:|---:|---|")
    for r in rows:
        print(f"| {r['file']} | {r['lean_s']:.2f} s | {r['lean_mib']:,.0f} MiB | "
              f"{r['first_s']:.2f} s ({r['import_s']:.2f} s) | {r['steady_s']:.2f} s | "
              f"{r['lean_s'] / r['steady_s']:.1f}× | {r['worker_mib']:,.0f} MiB | {r['ok']} |")


if __name__ == "__main__":
    main()
