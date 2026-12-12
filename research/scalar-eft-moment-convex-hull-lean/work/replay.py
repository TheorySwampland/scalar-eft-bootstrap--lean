"""Rebuild from a local source copy, releasing both locks after every one or two modules.

Prepare matching overrides with project.py --mathlib first. No project build
products are copied. Passing the same targets again continues from the last
success, including rebuilding modules whose source or local imports changed.
"""
import argparse
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "output"
PARENT = ROOT / "draft/.cache/replay"
COPY = PARENT / "output"
LOCAL = OUT / ".lake/hull.lock"
GLOBAL = Path("/Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock")
os.environ["LEAN_NUM_THREADS"] = "1"


def date():
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")


def digest(src):
    return hashlib.sha256(src.read_bytes()).hexdigest()


def copy_sources():
    for base in [OUT, ROOT/"input/comparator/lean"]:
        for here, dirs, files in os.walk(base):
            dirs[:] = [d for d in dirs if not d.startswith(".")]
            for name in files:
                if name.startswith("."):
                    continue
                src = Path(here)/name
                dst = PARENT/src.relative_to(ROOT)
                if not dst.exists() or digest(src) != digest(dst):
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(src, dst)
    cache = COPY/".lake"
    cache.mkdir(exist_ok=True)
    overrides = OUT/".lake/package-overrides.json"
    if overrides.is_file():
        dst = cache/overrides.name
        if not dst.exists() or digest(overrides) != digest(dst):
            shutil.copy2(overrides, dst)


def run(args, json_name=None, *, cwd=COPY):
    with LOCAL.open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        print(date(), " ".join(args), flush=True)
        start = time.monotonic()
        if GLOBAL.parent.is_dir() and Path("/usr/bin/lockf").is_file():
            args = ["/usr/bin/lockf", "-k", str(GLOBAL),
                    "/usr/bin/nice", "-n", "12", "/usr/bin/env", "LEAN_NUM_THREADS=1", *args]
        if json_name:
            file = (ROOT/"work/audit"/json_name).open("w")
        else:
            file = None
        try:
            result = subprocess.run(args, cwd=cwd, stdout=file)
        finally:
            if file:
                file.close()
        print(date(), "exit", result.returncode, f"{time.monotonic()-start:.1f}s including queue", flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)


def build(targets):
    mark = PARENT/"progress.json"
    progress = json.loads(mark.read_text()) if mark.is_file() else {}
    # Check all of the direct and transitive project sources, in dependency order.
    hashes = {}
    todo = []
    common = [digest(COPY/f) for f in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")]

    def visit(mod):
        if mod in hashes or mod.startswith("Mathlib."):
            return
        path = Path(mod.replace(".", "/"))
        src = COPY / path.with_suffix(".lean")
        refs = re.findall(r"^(?:public\s+)?import\s+([.\w]+)", src.read_text(), re.M)
        for ref in refs:
            visit(ref)
        parts = [*common, digest(src), *[hashes.get(r, r) for r in refs]]
        hashes[mod] = hashlib.sha256(" ".join(parts).encode()).hexdigest()
        obj = COPY/".lake/build/lib/lean"/path.with_suffix(".olean")
        if progress.get(mod) != hashes[mod] or not obj.exists():
            todo.append(mod)

    for target in targets:
        visit(target)
    print(date(), len(hashes), "modules in closure,", len(todo), "remaining", flush=True)
    for i in range(0, len(todo), 2):
        pair = todo[i:i+2]
        run(["lake", "build", *["+"+m for m in pair]])
        for mod in pair:
            progress[mod] = hashes[mod]
        mark.write_text(json.dumps(progress, indent=2)+"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", nargs="*")
    parser.add_argument("--comparator", action="store_true")
    parser.add_argument("--paranoid", action="store_true")
    parser.add_argument("--audit", choices=["Audit", "SupplementAudit"])
    opt = parser.parse_args()
    if not (opt.module or opt.audit or opt.comparator):
        parser.error("give a module name, --audit or --comparator")
    if opt.paranoid and not opt.comparator:
        parser.error("--paranoid requires --comparator")
    copy_sources()
    if opt.module:
        build(opt.module)
    if opt.audit:
        run(["lake", "env", "lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
             opt.audit+".lean"], opt.audit+".txt")
    if opt.comparator:
        flags = ["--paranoid"] if opt.paranoid else []
        if sys.platform == "darwin":
            flags.append("--inadvisably-no-sandbox")
        run(["lake", "comparator", *flags, "--json"], "paranoid.json" if opt.paranoid else "comparator.json")


if __name__ == "__main__":
    main()
