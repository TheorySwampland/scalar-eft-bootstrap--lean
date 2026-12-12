"""Check proof identities and existing compiler output. This does not run Lean."""
import argparse
from pathlib import Path
import re
import json

from project import OUT, THEOREM, UNIT, data, digest, guard_statement, require, source_closure
from accept import EXPORT, HEADER, RECEIPT, check_build, check_header, targets

AUDIT = UNIT / "work/audit"
CACHE = UNIT / "draft/.cache/replay/output"
NORMAL = {"propext", "Classical.choice", "Quot.sound"}


def axioms(audit, goals):
    src = (OUT / f"{audit}.lean").read_text()
    txt = (AUDIT / f"{audit}.txt").read_text()
    require("error:" not in txt and "sorryAx" not in txt, f"{audit} failed")
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", txt)
    clean = re.findall(r"'([^']+)' does not depend on any axioms", txt)
    checked = {n for n,_ in rows} | set(clean)
    for name, ax in rows:
        used = {s.strip() for s in ax.split(",")}
        require(used <= NORMAL, f"{name} has unexpected axioms {used - NORMAL}")
    requested = re.findall(r"^#print axioms (\S+)$", src, re.M)
    require(len(rows) + len(clean) == len(requested), f"{audit}: missing audit output")
    for req in requested:
        require(any(name == req or name.endswith("." + req) for name in checked), f"Missing {req}")
    for name in goals:
        require(name in checked, f"Missing theorem {name}")
    print(f"{audit}: {len(checked)} distinct axiom checks, standard set only")


def comparator(report, cached):
    r = json.loads((AUDIT / report).read_text())
    facts = r["report"]
    require(r["judgement"] == "accepted", "Comparator did not accept the theorem")
    config = json.loads((OUT / "comparator.json").read_text())
    for k,v in config.items():
        require(facts["config"][k] == v, f"Comparator field mismatch: {k}")
    for k in ["resolve_dependencies", "build_challenge", "export_challenge",
              "compare_statements", "check_axioms"]:
        require(facts[k]["judgement"] == "success", f"Failed or skipped step: {k}")
    for k in ["build_solution", "export_solution"]:
        expected = "skipped" if cached else "success"
        require(facts[k]["judgement"] == expected, f"Unexpected {k}, expected {expected}")
    if cached:
        check_header(HEADER.read_bytes())
        receipt = data(RECEIPT)
        require(receipt["command"] == ["lake","env","leanexport","Solution","--",*targets()],
                "Unexpected exporter arguments")
        names = [m.replace(".", "/") + ".lean" for m in source_closure(["Solution"])]
        names.extend(["lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json"])
        require(receipt["sources"] == {p:digest(OUT/p) for p in names}, "Changed export inputs")
        if EXPORT.is_file():
            with EXPORT.open("rb") as f:
                require(HEADER.read_bytes() == f.readline(), "Changed export header")
            require(receipt["sha256"] == digest(EXPORT), "Changed export file")
        print(f"Solution exported separately, {receipt['bytes']} bytes, sha256 {receipt['sha256']}")
    kernels = facts["kernel_reports"]
    require("Lean default" in kernels, "Missing Lean kernel")
    for k,entry in kernels.items():
        require(entry["judgement"] == "success", f"Kernel {k} failed")
    print(f"{report}: {r['judgement']}, sandboxed={r['sandboxed']}, kernels={', '.join(kernels)}")


def snapshot(supplement):
    targets = ["Solution"]
    if supplement:
        targets.extend(["Supplement","ScalarHull.StringWeightOne"])
    mods = sorted(source_closure(targets))
    paths = [Path(m.replace(".", "/") + ".lean") for m in mods]
    paths += [Path(f) for f in ["lakefile.toml","lean-toolchain","lake-manifest.json",
                                 "comparator.json","Audit.lean"]]
    if supplement:
        paths.append(Path("SupplementAudit.lean"))
    snap = AUDIT / ("supplement.sha256" if supplement else "solution.sha256")
    current = "".join(f"{digest(OUT / p)}  {p}\n" for p in paths)
    if args.record and args.cached:
        check_build(supplement)
    if args.record and not args.cached:
        require(CACHE.is_dir(), "No staged build to record")
        for p in paths:
            require(digest(CACHE/p) == digest(OUT/p), f"Staged copy differs in {p}")
        for m in mods:
            obj = CACHE / ".lake/build/lib/lean" / (m.replace(".", "/")+".olean")
            require(obj.is_file(), f"Object missing for {m}")
    if args.record:
        snap.write_text(current)
    require(snap.read_text() == current, f"{snap.name} differs from the solution sources")
    print(f"Source manifest matches {len(mods)} modules and {len(paths) - len(mods)} verification inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--supplement", action="store_true")
    parser.add_argument("--paranoid", action="store_true")
    parser.add_argument("--cached", action="store_true",
                        help="verify the separate export and comparator report from accept.py")
    parser.add_argument("--record", action="store_true", help="record digests after a verified build")
    args = parser.parse_args()
    guard_statement()
    axioms("Audit", [THEOREM, "ScalarHull.counterexample_of_pos", "ScalarHull.hull_sign"])
    comparator("comparator.json", args.cached)
    if args.paranoid:
        comparator("paranoid.json", False)
    if args.supplement:
        axioms("SupplementAudit", ["ScalarHull.counterexample", "ScalarHull.exhaustion_fails",
                                  "ScalarHull.optimalWeight_lower", "ScalarHull.optimalWeight_pos",
                                  "ScalarHull.completedHull_strict", "ScalarHull.optimalWeight_gt_half"])
    snapshot(args.supplement)
