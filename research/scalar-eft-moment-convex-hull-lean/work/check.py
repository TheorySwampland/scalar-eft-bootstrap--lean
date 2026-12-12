"""A single local incremental Lean queue, including the Lake environment probe."""
import fcntl
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic

BASE = Path(__file__).resolve().parents[1]
os.chdir(BASE / "output")
os.environ["LEAN_NUM_THREADS"] = "1"
dir = Path(".lake/build/lib/lean")
dir.mkdir(parents=True, exist_ok=True)
cache = Path(".lake/hull-env")
if not sys.argv[1:]:
    raise SystemExit("uv run work/check.py ScalarHull/File.lean [../draft/probe.lean ...] or --lake ...")

def shared(argv):
    # The local lock below admits only one process to the machine-wide queue.
    queue = Path("/Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock")
    if queue.parent.is_dir() and Path("/usr/bin/lockf").is_file():
        return ["/usr/bin/lockf", "-k", str(queue), "/usr/bin/nice", "-n", "12", "/usr/bin/env", "LEAN_NUM_THREADS=1", *argv]
    return argv

def run(argv):
    code = subprocess.call(shared(argv))
    if code:
        raise SystemExit(code)

def check(source):
    with Path(".lake/hull.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        start = monotonic()
        if source == "--lake":
            run(["lake", *sys.argv[2:]])
            return
        if not cache.exists() or any(Path(p).exists() and Path(p).stat().st_mtime > cache.stat().st_mtime
                for p in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", ".lake/package-overrides.json")):
            cache.write_bytes(subprocess.check_output(shared(["lake", "env", "printenv", "LEAN_PATH"])))
        os.environ["LEAN_PATH"] = cache.read_text().strip()
        path = Path(source)
        if not path.is_file() or path.suffix != ".lean":
            raise SystemExit(f"no Lean input {path} under output/")
        opt = ["lean", "-j1"]
        if not source.startswith("TauCeti/"):
            opt.extend(["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"])
        if not source.startswith("../"):
            obj = dir / path.with_suffix(".olean")
            obj.parent.mkdir(exist_ok=True, parents=True)
            opt.extend(["-o", str(obj)])
        else:
            opt.append("-R" + str(BASE))
        print(f"Checking {source}", flush=True)
        run([*opt, source])
        print(f"OK {source} ({monotonic()-start:.1f}s)", flush=True)

if sys.argv[1] == "--lake":
    check("--lake")
else:
    for src in sys.argv[1:]:
        check(src)
