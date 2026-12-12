# Scalar EFT moment hull · Atlas 0102

[Guide and manuscript map](Guide.md) · [Statement and verification](../work/verification.md) · [Unit status](../work/STATE.md) · [Pinned statement](../input/comparator/problem/0102-scalar-eft-moment-convex-hull/statement.md) · [Source and license](notice/README.md)

The [pinned comparator report](../work/audit/comparator.json) accepts the original Refutation. The [Lean audit](../work/audit/Audit.txt) records its type and the three transitive axioms. The comparison used a separately exported incremental solution and the default Lean kernel, with the sandbox disabled on macOS. The [separate supplement audit](../work/audit/SupplementAudit.txt) confirms the positive-weight bound and strict inclusion. See [verification scope](../work/verification.md).

## Entry

| Target | Scope |
| --- | --- |
| [Solution](Solution.lean) | Exact Refutation challenge. It assumes the conjunction, uses the threshold-two instance of its first clause and derives a contradiction to its second clause. |
| [Supplement](Supplement.lean) | Independent positive-weight theorem, raw counterexample, strict inclusion and a sharper threshold-two estimate. |
| [Audit](Audit.lean) | Main type, the common predicate and transitive axioms. |
| [SupplementAudit](SupplementAudit.lean) | Additional types and transitive axioms of the tower and its corollaries. |

The [definition file](ResearchAtlas/Atlas0102ScalarEftMomentConvexHull/Definition.lean) is byte-identical to the comparator source. The two challenge templates are outside this directory. The separate `Challenge` target exists solely for comparison against the original negative challenge. The default build requests `Solution` only.

## Reproduction

Use elan with [Lean 4.37.0-rc1](lean-toolchain) and the committed [lockfile](lake-manifest.json). The direct dependency is mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The unrelated constructive QFT dependency of the Atlas workspace is absent from the standalone project. All 27 imported Tau Ceti modules are included as source. A standalone network build starts in this directory.

```sh
export LEAN_NUM_THREADS=1
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get
lake build Solution
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Audit.lean
lake build Supplement +ScalarHull.StringWeightOne
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false SupplementAudit.lean
```

To compile a reusable module alone, choose its exact target, for example `lake build +ScalarHull.Bound`. The target `+ScalarHull.StringWeightOne` proves the unit-spacing estimate by a finite sum and a telescoping bound. It is also imported by the supplement.

## Local cache

The optional helper [project.py](../work/project.py) runs from the unit root. It validates the two pinned inputs, the local import graph, dependencies and licenses. With a shared Mathlib path it also verifies the Git revisions and installs the matching overrides in the ignored build directory. Existing, different overrides are preserved.

```sh
uv run --no-project work/project.py
uv run --no-project work/project.py --mathlib <mathlib-directory>
```

[replay.py](../work/replay.py) copies sources and the optional local overrides into `draft/.cache/replay/`. It shares a local compilation lock with [check.py](../work/check.py) and releases the machine-wide queue after at most two new project modules. Its progress table is disposable. Run the following in the unit root with the pinned dependencies available.

```sh
uv run --no-project work/replay.py Solution
uv run --no-project work/replay.py --audit Audit
uv run --no-project work/replay.py Supplement ScalarHull.StringWeightOne
uv run --no-project work/replay.py --audit SupplementAudit
```

## Comparator

Keep the original sibling `../input/comparator/lean/` tree for comparison. For the Linux sandbox the sibling must remain readable. Place the full unit outside the paths hidden by bubblewrap (`/home`, `/root`, `/tmp` and `/run/user`). In a trusted clean copy without an existing `.lake` directory, run `LEAN_NUM_THREADS=1 lake comparator --json` from the output directory. The [configuration](comparator.json) names only the original Refutation theorem. It permits `propext`, `Classical.choice` and `Quot.sound`. Verification of the supplement is separate.

The local macOS replay uses the toolchain's explicit `--inadvisably-no-sandbox` option for inspected trusted sources. This mode provides no sandbox. Use `uv run --no-project work/replay.py --comparator` from the unit root for the staged local copy. The optional `--paranoid` flag also runs the bundled independent checkers.

## Incremental verification

For a resource-limited machine [check.py](../work/check.py) uses the search path from the locked Lake environment. It writes module objects under the ignored `.lake/build/lib/lean` tree. Modules are compiled in import order. The `--pair` option accepts exactly two adjacent modules and checks them serially. [accept.py](../work/accept.py) checks for missing objects or changed sources and runs each acceptance step separately. From the unit root, after building the modules, use

```sh
uv run --no-project work/accept.py Audit
uv run --no-project work/accept.py export
uv run --no-project work/accept.py compare
uv run --no-project work/accept.py SupplementAudit
uv run --no-project work/evidence.py --cached --supplement
```

The export uses the bundled `leanexport` and the declaration list of [the pinned comparator](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/lake/Lake/CLI/Check.lean). The comparator builds and exports the original challenge in a separate source copy. It reads the answer using `--solution-from-export`. The report marks its own solution build and export as skipped. Check the separate export receipt as well as the comparison, transitive axioms and kernel result. This local procedure uses existing build products and no macOS sandbox. The clean Linux procedure above has different trust assumptions.

The source manifests under `../work/audit/` are relative to this directory. The evidence script checks archived outputs against the sources and does not itself invoke a theorem prover. Only use its `--record` option to write a fresh manifest after successful verification.
