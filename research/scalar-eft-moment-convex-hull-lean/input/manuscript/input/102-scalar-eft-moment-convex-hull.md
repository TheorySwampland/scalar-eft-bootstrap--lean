# 102. Scalar EFT moment-hull exhaustion

[Main comparison table](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/hep-th-open-problems-significance-2026-09-28.md#problem-102)

Stable problem ID: 102. Admitted 2026-10-23.

[Evaluation criteria](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/evaluation-criteria-v2-2026-09-28.md) · [Second admission audit](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/broad-expansion-second-admission-audit-2026-10-23.md) · [Exact formulation record](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/scalar-eft-convex-hull-refinement-2026-10-22.md)

Reviewed 2026-10-23. **Well-posedness: Pass. Precision: A. Open status: Status uncertain.** No matching resolution of the exact moment-space version was located. The source's amplitude conjecture remains supported as open, but it is not automatically equivalent to this candidate.

Current significance reviewed 2026-10-23: **physics Tier 2 lower; mathematics Tier 2 lower**. Both plausible ranges are Tier 2 lower–upper, with medium confidence. The resolved compactness issue below is part of the current baseline and receives no credit as a future open contribution.

## Specified proposition

Use exactly definitions (F1)–(F7) in [Sections 2–3 of the formulation record](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/scalar-eft-convex-hull-refinement-2026-10-22.md#2-complete-coefficient-and-measure-spaces). These definitions are pinned to [Berman–Elvang–Geiser–Lin, arXiv:2412.13368v1, equations (2.4), (2.38), (2.45)–(2.49) and Sections 4.1–4.2](https://arxiv.org/html/2412.13368v1). The complete formal contract is incorporated here without changing its measure class, kernels, topology, or support conventions.

In particular:

- The spacetime dimension is four. The reference mass-squared gap is one, and the normalization is \(g_2=1\). Massless pole terms and the unconstrained constant \(g_0\) are outside the data.
- The coordinate space \(V=\mathbb R^I\), with \(I=\{(m,n)\ge0:2m+3n\ge2\}\), has its product topology. It includes every coefficient of \((s^2+t^2+u^2)^m(stu)^n\), rather than just one coefficient per degree.
- A raw feasible pair consists of a crossing-symmetric formal coefficient sequence and positive measures \(p_j\) on \(y\ge1\), for all even \(j\ge2\), with \(\sum_jp_j([1,\infty))=1\). The same measures satisfy every absolutely convergent 2SDR equation (F3). No analytic reconstruction theorem is assumed.
- \(C_0\) is the projection of raw feasible pairs to coefficients, and \(C=\overline{C_0}\).
- For a real \(\mu>1\), \(G_\mu\) consists of \((g,b)\) represented by \(p=b\delta_{(2,1)}+r\), where \(r\ge0\) is supported at even positive spins and \(y\ge\mu\). The number \(\mu\) is a lower bound on the remaining mass-squared support; a state need not occur exactly there.
- \(K_\mu=\overline{G_\mu}\subset V\times[0,1]\), \(\beta_\mu=\sup_{(g,b)\in G_\mu}b\), and \(E_\mu=\{g:(g,\beta_\mu)\in K_\mu\}\). Thus \(E_\mu\) retains every coefficientwise limit of near-maximizers and the marked threshold weight. It is not defined by selecting a unique extremal amplitude.
- \((S_\lambda g)_{m,n}=\lambda^{2-(2m+3n)}g_{m,n}\), for \(\lambda\ge1\), rescales mass squared and restores \(g_2=1\).

The remaining affirmative proposition is

\[
\boxed{
\beta_\mu>0\quad\text{for every real }\mu>1,
\qquad
C=\overline{\operatorname{conv}}^{\,V}
\{S_\lambda e:\mu>1,\ \lambda\ge1,\ e\in E_\mu\}.
}
\tag{CH-M-rem}
\]

The hull uses finite convex combinations followed by coefficientwise closure. The closure supplies endpoints only through actual limits; there is no asserted interchange of a spin cutoff, derivative cutoff, optimization, and projection. Equivalently, the exhaustion clause requires approximation on every finite set of coefficient coordinates to arbitrary positive accuracy.

The original record also included \(E_\mu\ne\varnothing\) as a conjectural clause. The proof below derives it from the fixed definitions, so (CH-M-rem) has the same truth value as the original (CH-M); no extra hypothesis or weaker domain has been introduced in this update. The source's stronger actual-amplitude / unique-curve reading remains B for the four bridges listed in [Section 7 of the formulation record](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/scalar-eft-convex-hull-refinement-2026-10-22.md#7-relation-to-the-stronger-original-reading).

**Scope:** candidate formalization / moment-space version of a source conjecture. It classifies a closed formal positivity region. It does not classify UV-complete QFTs, impose full nonlinear unitarity, prove amplitude reconstruction, or assert uniqueness of the extremizers.

## Established baseline from this admission audit

### All coefficient coordinates are bounded; limiting maximizers exist

Write \(\mathbb E_p\) for integration against the probability measure on \((j,y)\), set \(L=j(j+1)\) and \(X=L/y\), and regard the kernels in (F2) as polynomials in \(L\). In four dimensions,

\[
v_{j,n}=\frac{\prod_{a=0}^{n-1}[L-a(a+1)]}{(n!)^2}.
\]

This polynomial formula agrees with the stipulated zero value for integers \(n>j\), because the product then contains the vanishing factor with \(a=j\).

First, the degree-four null equation gives an explicit low-moment bound. Since

\[
w_{j;4,0}=2,\qquad w_{j;4,2}=6-4L+\tfrac12L^2,
\]

crossing \(a_{42}=3a_{40}\) implies

\[
\mathbb E_p[X^2]=8\mathbb E_p[L/y^2]
\le8\mathbb E_p[X]\le8\sqrt{\mathbb E_p[X^2]},
\qquad \mathbb E_p[X^2]\le64.
\tag{B1}
\]

The moment in this calculation is finite: (F3) makes \(\mathbb E_p[y^{-2}|w_{4,2}|]\) finite, and the positive leading quadratic term bounds \(L^2\) by a constant times \(|w_{4,2}|+1\). Thus (B1) does not apply Cauchy–Schwarz to an unestablished finite quantity.

For each integer \(r\ge3\), use the crossing relation \(a_{r+2,r}=a_{r+2,2}\). Define

\[
F_r(L)=w_{j;r+2,r}-w_{j;r+2,2}.
\]

Its degree is \(r\), with leading coefficient \(2/(r!)^2\): the highest term comes from \(n=q=r\) in (F2), whereas the subtracted kernel has degree at most two. Hence, for example,

\[
c_r=\frac1{(r!)^2},\qquad
C_r=\max\left(0,\sup_{L\ge0}\{c_rL^r-F_r(L)\}\right)<\infty
\]

satisfy \(F_r(L)\ge c_rL^r-C_r\). Absolute integrability in (F3) and this coercive inequality justify the following bound:

\[
0=\mathbb E_p[y^{-r}F_r(L)]
\ge c_r\mathbb E_p[X^r]-C_r\mathbb E_p[y^{-r}],
\qquad
\mathbb E_p[X^r]\le C_r/c_r.
\tag{B2}
\]

Every allowed kernel \(w_{j;kq}\) is a polynomial in \(L\) of degree at most \(q\). Its monomials satisfy

\[
y^{2-k}L^a=X^a y^{a+2-k}\le X^a
\qquad(0\le a\le q\le k-2).
\]

Equations (B1)–(B2), including \(\mathbb E_p[X]\le8\), therefore bound every \(a_{kq}\) uniformly over \(C_0\). At each fixed degree, the coefficient-completeness argument in [Section 4 of the formulation record](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/scalar-eft-convex-hull-refinement-2026-10-22.md#4-checks-already-completed) gives an injective finite-dimensional linear map from the independent \(g\)'s to these \(a\)'s. Its inverse on its image bounds every individual \(g_{m,n}\).

Consequently \(C\) is a closed subset of a product of compact intervals and is compact in the specified product topology. The earlier scalar-subtracted infinite-spin witness makes every \(G_\mu\) nonempty. Therefore \(K_\mu\subset C\times[0,1]\) is nonempty and compact; its continuous \(b\)-coordinate attains its supremum \(\beta_\mu\). In particular, every \(E_\mu\) is nonempty, compact, and convex. This proves existence of coefficient limits of near-maximizers, not a maximizing raw measure or analytic amplitude.

This is a deduction from the chosen equations, independently checked during this audit. It is compatible with the bounded-coefficient program of [Caron-Huot–Van Duong, arXiv:2011.02957v2, Sections 3–4 and Appendix B](https://arxiv.org/pdf/2011.02957v2); the proof here does not infer an all-order theorem solely from that paper's abstract or its tabulated finite-order bounds. No novelty claim is made for the bound or compactness argument.

### Positive threshold weight for every \(1<\mu\le3\)

The supersymmetric DBI scalar amplitude gives a useful witness independent of the conjectured extremizers. At \(D=4\), source [equation (6.1) and Section 6.1](https://arxiv.org/html/2412.13368v1) give

\[
p_2(\{1\})=\frac{|\lambda_2|^2}{g_2}=\frac4{3\pi^2}>0.
\]

At mass squared one the only spins are zero and two, and all other massive levels lie at mass squared at least three. Remove the entire spin-zero measure from its normalized positive dispersive data. Each scalar atom separately has a crossing-symmetric scalar-exchange coefficient sequence, so removal preserves all formal crossing equations. Integrability also survives. If \(m=1-p_{0,\mathrm{total}}\), the remaining mass satisfies \(4/(3\pi^2)\le m\le1\). Renormalize by \(m\); this gives a raw feasible scalarless pair with

\[
b=\frac4{3\pi^2m}\ge\frac4{3\pi^2}.
\]

The same pair is in \(G_\mu\) for every \(1<\mu\le3\). Thus

\[
\boxed{\beta_\mu\ge\frac4{3\pi^2}>0\quad(1<\mu\le3).}
\tag{B3}
\]

This subtraction is a measure-space argument and does not need a new assertion about analytic convergence of an infinite scalar-subtracted amplitude. The bounded audit did not establish a positive witness for arbitrary \(\mu>3\). The monotonicity \(\beta_\nu\le\beta_\mu\) for \(\nu\ge\mu\) is useful but cannot extend a lower bound to larger thresholds.

## Well-posedness and nontriviality audit

**Precision A.** **Well-posedness verdict: Pass.** Sections 2–3 and equations (F1)–(F7) of the linked record fix the objects, support, normalization, all quantifiers, integrability, topology and completion criterion. All spins and all orders refer to the same measures. The extra conjectural existence clause in the historical statement is now a theorem of those definitions. Positivity at every threshold and the remaining exhaustion equality are recognizable proof-or-counterexample targets.

The following checks distinguish the target from an automatic convex decomposition:

- The inclusion of the asserted hull in \(C\) follows from convexity and mass scaling; the reverse inclusion remains the substantive claim.
- Compact convex sets are generated by their extreme points, but this does not identify their extreme points with the restricted threshold-atom maximizers \(E_\mu\). Allowing every limiting maximizer changes the source's unique-curve claim and does not make the generating statement a definition.
- The hypothetical all-zero-objective degeneracy in the earlier record is now excluded outright by (B3). Keeping \(\beta_\mu>0\) for every \(\mu>1\) also prevents silently replacing high-threshold extremizers by zero-atom rescalings if a finite threshold obstruction exists.
- The raw single spin-two atom violates the degree-four null equation; it is not a positive-weight witness at arbitrary threshold. The borderline pure spin-two exchange amplitude does not obey the strict source Regge condition. It cannot replace an explicit feasible measure.
- The normalized contact vector remains in \(C\setminus C_0\). Compactness of \(C\) does not undo the intentional distinction between coefficient limits and actual spectral representations.

A counterexample may be a finite \(\mu>3\) with \(\beta_\mu=0\), or a point of \(C\) outside the proposed closed hull. In the latter case, separation can be witnessed by a continuous linear functional depending on finitely many coefficient coordinates. Finite numerical truncations can suggest such a witness, but a valid refutation must establish the full feasible point and separation from the stated infinite family.

## Open audit through 2026-10-23

**Exact-status verdict: uncertain; no proof or counterexample located. Recommendation: retain that explicit status on admission.** The audit has removed a real auxiliary gap and verified a nontrivial range of positive threshold weights. It has not converted the newly chosen completion into the source's literal conjecture, so the source's open status is not imported as an equivalence theorem.

The relevant comparison is as follows:

| Result or proposal checked | Relation to this target |
| --- | --- |
| [2412.13368v1, Sections 4.1–4.2](https://arxiv.org/html/2412.13368v1), with the [May 2026 publication](https://doi.org/10.1007/JHEP05(2026)149) | Proposes the scalarless hull and reports finite numerical tests. It does not prove the all-order exhaustion or the exact moment/amplitude equivalence selected here. |
| [2011.02957v2](https://arxiv.org/pdf/2011.02957v2) | Provides dispersive bounds, null constraints and extremal examples. The compactness argument above is treated as baseline; boundedness itself is not the unresolved classification. |
| [Berman–Geiser, 2412.17902v2](https://arxiv.org/abs/2412.17902v2) | Proves sequential spectral constraints under discrete-mass and finite-spin-at-each-level assumptions. These do not exhaust our full measure class or identify its convex generators. |
| [Bonnefoy et al., Geometry of Effective Field Theory Positivity Cones, 2026](https://doi.org/10.1007/s00023-026-01687-y) | Classifies a finite-dimensional forward-limit flavor cone up to three flavors. It does not classify the infinite set of energy/angular moments with the marked spin-two threshold objective. |
| [Elvang–Herderschee–Morales, 2601.11705v3](https://arxiv.org/abs/2601.11705v3) | Adds maximal supersymmetry, planar SYM data and higher-point factorization/parity constraints. Its abstract describes evidence for a unique string completion in that more restricted setting, not a proof of the general scalarless moment hull. |

Targeted searches used the source identifier and title, “scalarless convex hull proof”, “extremal EFT all coefficients bounded”, “positivity cones”, and “massive spin-2 arbitrary gap”. The audit did not locate a primary result proving positive weight for every threshold or the exact hull equality. The source's Section 5.5 discussion of known analytic families also cannot substitute for an arbitrary-threshold witness: it studies specified trajectories and does not assert the required all-threshold construction. Search non-detection is not a proof that a result does not exist. AI-generated paper reviews were excluded as evidence.

The unresolved status concerns the exact candidate formalization, not merely whether the published source still uses the word conjecture. If a later bridge shows that the all-maximizer moment version follows from an existing theorem, its status should be revised without preserving a nominally open problem.

## Current significance and distinction from existing entries

**Pure theoretical physics: Tier 2, lower.** The affirmative result would identify a specific class of threshold optimizers as generators of the complete chosen scalar EFT positivity region. That supplies a structural description beyond coefficient bounds and sampled numerical projections. Its physical reach remains the weak-coupling four-point dispersive problem; neither a unique analytic family nor a microscopic completion follows. The compactness and positive-weight result for \(\mu\le3\) above are already included in the baseline.

**Mathematics: Tier 2, lower.** The remaining contribution is a generator classification for an infinite, crossing-constrained positive-moment body. The family is selected by a fixed spectral optimization, rather than by allowing arbitrary supporting functionals. Compactness alone is elementary once the kernel coercivity is exposed; it is not credited again. The source-to-moment comparison and reconstruction of analytic amplitudes remain additional questions.

**Ranges and confidence:** physics Tier 2 lower–upper, medium; mathematics Tier 2 lower–upper, medium. These refer to a complete affirmative resolution of (CH-M-rem), with no anticipated credit for unknown methods or stronger unique-curve results. A counterexample's significance depends on what fails: a finite-dimensional separation of a substantial portion of the region would carry a different consequence from only a large-threshold existence obstruction. There are no unfinished definitions in this version, so no dagger marker is needed; uncertainty about whether a resolution exists is recorded in open status instead.

The target does not duplicate [the tree amplituhedron problem](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/problems/06-tree-amplituhedron-positive-geometry.md), which asks about positive geometry, or [Froissart growth with exact elastic unitarity](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/problems/61-froissart-growth-elastic-unitarity.md), which fixes a nonlinear analytic scattering class. It also adds no new version of the atlas's already listed perturbative amplitude identities.

**Bounded next step:** attempt an explicit positive-measure witness at one threshold above three, while searching for a finite-coordinate inequality that distinguishes the restricted generator hull from the full compact body. A proof of arbitrary-threshold positivity would close the remaining auxiliary clause; exhaustion would still be the main classification problem. Neither task is required to make the present statement precise.
