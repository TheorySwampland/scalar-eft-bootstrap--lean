"""Check the pinned input, source import graph, licenses and optional shared overrides.

From the unit root run 'uv run work/project.py' or pass '--mathlib PATH' to
validate a shared checkout and install its Lake overrides locally.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess

UNIT = Path(__file__).resolve().parents[1]
OUT = UNIT / "output"
REF = UNIT / "input/comparator/lean"
ATLAS = Path("ResearchAtlas/Atlas0102ScalarEftMomentConvexHull")
THEOREM = "ResearchAtlas.Atlas0102ScalarEftMomentConvexHull.Refutation.not_scalar_moment_hull_exhaustion"
EXPECTED = {
    ATLAS / "Definition.lean": "f5a51a60035b200a59b70624403d868db3377b95215371cbbd618de34f94ce37",
    ATLAS / "Refutation/Challenge.lean": "48e0c824dadee2534f29b630a5059498f562b000e599e79bcf5990ff80ae49ef",
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(p):
    # The comparator export can be much larger than all project sources combined.
    h = hashlib.sha256()
    with p.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def data(p):
    return json.loads(p.read_text())


def guard_statement():
    for file, sha in EXPECTED.items():
        require(digest(REF / file) == sha, f"Original input mismatch: {file}")
    for file in [ATLAS / "Definition.lean", Path("lean-toolchain")]:
        require((OUT / file).read_bytes() == (REF / file).read_bytes(), f"Changed input: {file}")
    challenge = (REF / ATLAS / "Refutation/Challenge.lean").read_text()
    answer = (OUT / "Solution.lean").read_text()
    for line in challenge.splitlines():
        if line.startswith(("theorem ", "namespace ", "end ")):
            require(line in answer.splitlines(), f"Mismatch: {line}")
    config = data(OUT / "comparator.json")
    require(config["theorem_names"] == [THEOREM], "Comparator target mismatch")
    require(config["solution_module"] == "Solution" and config["challenge_module"] == "Challenge",
            "Separate challenge and solution modules are required")
    require(set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"},
            "Axiom list changed")
    print("Original input, type header and Comparator configuration match.")


def source_closure(roots):
    seen = set()
    todo = list(roots)
    while todo:
        mod = todo.pop()
        if mod in seen or mod.startswith("Mathlib."):
            continue
        require(mod != "Challenge" and ".Challenge" not in mod, f"Challenge import: {mod}")
        src = OUT / (mod.replace(".", "/") + ".lean")
        txt = src.read_text()
        # A quick lint supplements the actual kernel and transitive axiom audit.
        require(not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom)\b", txt),
                f"Unexpected proof escape in {src.name}")
        seen.add(mod)
        todo.extend(re.findall(r"^(?:public\s+)?import\s+([.\w]+)", txt, re.M))
    return seen


def count_sources():
    main = source_closure(["Solution"])
    both = main | source_closure(["Supplement", "ScalarHull.StringWeightOne"])
    vendor = {m for m in both if m.startswith("TauCeti.")}
    pinned = {m for m in both if m.startswith("ResearchAtlas.")}
    require(pinned == {str(ATLAS).replace("/", ".") + ".Definition"}, "Changed definition graph")
    for desc, mods in [("Atlas definition", pinned), ("Tau Ceti", vendor),
                       ("Main local", main - vendor - pinned),
                       ("Additional local", both - main - vendor - pinned)]:
        total = sum(len((OUT / (m.replace(".", "/") + ".lean")).read_text().splitlines()) for m in mods)
        print(f"{desc}: {len(mods)} modules, {total} lines")
    orphan = {p.stem for p in (OUT/"ScalarHull").glob("*.lean")
              if "ScalarHull." + p.stem not in both}
    if orphan:
        print("Additional modules outside the two closures:", sorted(orphan))


def verify_digest_list(manifest, root):
    for line in manifest.read_text().splitlines():
        sha, name = line.split("  ", 1)
        require(digest(root / name) == sha, f"Source hash mismatch: {name}")


def lake_override(mathlib):
    packages = data(OUT / "lake-manifest.json")["packages"]
    expected = data(REF / "lake-manifest.json")["packages"]
    require(packages == [p for p in expected if p["name"] != "constructive_qft_comparator"],
            "The standalone package must retain exactly the applicable Atlas pins")
    by_name = {}
    for line in (OUT/"notice/Lake.tsv").read_text().splitlines()[1:]:
        name, rev, text, sha = line.split("\t")
        require(digest(OUT/"notice"/text) == sha, f"License hash mismatch: {name}")
        by_name[name] = rev, sha
    rows = []
    for p in packages:
        name = p["name"]
        require(by_name[name][0] == p["rev"], f"Revision mismatch: {name}")
        if not mathlib:
            continue
        d = mathlib if name == "mathlib" else mathlib/".lake/packages"/name
        def git(*args):
            return subprocess.check_output(["git", "-C", d, *args], text=True).strip()
        require(git("rev-parse", "HEAD") == p["rev"], f"Wrong checkout: {name}")
        require(not git("status", "--porcelain", "--untracked-files=no"), f"Tracked changes: {name}")
        require(digest(d/"LICENSE") == by_name[name][1], f"License mismatch: {name}")
        rows.append({k:p[k] for k in ("name","scope","inherited","configFile","manifestFile")}
                    | {"type":"path", "dir":str(d)})
    if mathlib:
        obj = {"schemaVersion":"1.2.0", "packages":rows}
        path = OUT/".lake/package-overrides.json"
        if path.exists():
            require(data(path) == obj, f"Different overrides already exist in {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(obj, indent=2)+"\n")
        print("Shared cache checkout verified. Overrides ready.")
    print(f"{len(packages)} Lake revisions and license digests match.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path)
    args = parser.parse_args()
    guard_statement()
    count_sources()
    verify_digest_list(OUT/"notice/TauCeti.sha256", OUT)
    verify_digest_list(UNIT/"input/SHA256", UNIT/"input")
    lake_override(args.mathlib.resolve() if args.mathlib else None)
