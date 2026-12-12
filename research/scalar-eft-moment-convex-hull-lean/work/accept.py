"""Run one verification step using the incremental project objects.

The export uses the declarations requested by the pinned Lake comparator.
Comparison builds and exports the original challenge in the staging directory.
Neither source file imports the other. No project-wide build is requested.
"""
import argparse
import json
import os
from pathlib import Path
import sys

from project import OUT, UNIT, data, digest, guard_statement, require, source_closure
from replay import COPY, copy_sources, date, run

EVIDENCE = UNIT / "work/audit"
EXPORT = UNIT / "draft/.cache/Solution.export"
RECEIPT = EVIDENCE / "export.json"
HEADER = EVIDENCE / "export-header.json"
LEAN_COMMIT = "0b77e12952ad39077d80d8bd6b66d601f225c321"

# Lean v4.37.0-rc1, src/lean/lake/Lake/CLI/Check.lean
# builtinTargets, primitiveTargets and compareIt. The config includes Quot.sound.
BUILTIN = "Quot Quot.mk Quot.lift Quot.ind".split()
PRIMITIVE = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()


def targets():
    c = data(OUT/"comparator.json")
    return [*BUILTIN, *c["theorem_names"], *c["permitted_axioms"], *PRIMITIVE,
            *c.get("definition_names", [])]


def check_build(supplement=False):
    roots = ["Solution"]
    if supplement:
        roots.extend(["Supplement", "ScalarHull.StringWeightOne"])
    checked = {}
    for name in sorted(source_closure(roots)):
        rel = Path(name.replace(".", "/"))
        src = rel.with_suffix(".lean")
        obj = OUT/".lake/build/lib/lean"/rel.with_suffix(".olean")
        require(obj.is_file(), f"Missing {obj.name}")
        changed = [n for n in source_closure([name]) if
                   (OUT / (n.replace(".", "/") + ".lean")).stat().st_mtime_ns > obj.stat().st_mtime_ns]
        require(not changed, f"Stale {name} after {changed}")
        checked[str(src)] = digest(OUT/src)
    for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json"]:
        checked[name] = digest(OUT/name)
    return checked


def check_header(line):
    meta = json.loads(line)["meta"]
    require(meta["lean"]["githash"] == LEAN_COMMIT, "Unexpected Lean compiler commit")
    require((OUT/"lean-toolchain").read_text().strip() == "leanprover/lean4:v"+meta["lean"]["version"],
            "Export version and project toolchain differ")
    require(meta["exporter"]["name"] == "lean4export", "Unexpected exporter")


def export():
    sources = check_build()
    args = ["lake", "env", "leanexport", "Solution", "--", *targets()]
    run(args, EXPORT, cwd=OUT)
    require(EXPORT.stat().st_size > 0, "Empty solution export")
    with EXPORT.open("rb") as f:
        line = f.readline()
    check_header(line)
    HEADER.write_bytes(line)
    require(check_build() == sources, "Sources changed during export")
    info = {"utc":date(), "command":args, "sources":sources,
            "bytes":EXPORT.stat().st_size, "sha256":digest(EXPORT)}
    RECEIPT.write_text(json.dumps(info, indent=2)+"\n")


def compare():
    receipt = data(RECEIPT)
    require(receipt["sources"] == check_build(), "Changed solution after export")
    require(receipt["sha256"] == digest(EXPORT), "Changed solution export")
    copy_sources()
    flags = ["--inadvisably-no-sandbox"] if sys.platform == "darwin" else []
    run(["lake", "comparator", "--solution-from-export", os.path.relpath(EXPORT, COPY), *flags, "--json"],
        "comparator.json")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("step", choices=["Audit", "SupplementAudit", "export", "compare"])
    step = parser.parse_args().step
    guard_statement()
    if step == "export":
        export()
    elif step == "compare":
        compare()
    else:
        check_build(step == "SupplementAudit")
        run(["lake", "env", "lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
             step+".lean"], step+".txt", cwd=OUT)


if __name__ == "__main__":
    main()
