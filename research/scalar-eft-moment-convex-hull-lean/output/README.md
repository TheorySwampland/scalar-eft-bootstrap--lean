# Scalar EFT moment hull

This Lake project targets the negative challenge for Atlas 0102. The pinned definition is in [Definition.lean](ResearchAtlas/Atlas0102ScalarEftMomentConvexHull/Definition.lean). Challenge modules are outside the solution project.

## Build

Use elan with the supplied `lean-toolchain` and retain `lake-manifest.json`. The sole remote dependency is mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and its transitive packages. For a standalone installation run `lake exe cache get` if the mathlib cache is available. Build a module with `LEAN_NUM_THREADS=1 lake build ScalarHull.Core`. On a machine that already has the matching checkout and dependency caches, Lake accepts a local `.lake/package-overrides.json`. This local file is excluded from version control.

## Source

* [ScalarHull/Core.lean](ScalarHull/Core.lean) defines a grid indexed by the powers of the two independent variables, its spectral projection and its contribution from one mass.
* [TauCeti](TauCeti) contains selected Legendre dependencies from [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c), under the [Apache 2.0 license](notice/TauCeti-LICENSE). Original author notices are retained.
