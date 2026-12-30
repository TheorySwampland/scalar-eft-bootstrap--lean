# Scalar EFT convex-hull classification: an exact moment-space candidate

Date and literature cutoff: 2026-10-22. Unnumbered formulation record; not an atlas admission. This record uses the atlas's current evaluation criteria and preserves the stronger amplitude interpretation as a separate B-grade target.

**Admission follow-up, 2026-10-23:** the remaining moment-space proposition is now [main-table problem #102](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/problems/102-scalar-eft-moment-convex-hull.md). Its audit derives compactness of the coefficient body, existence of every limiting optimizer set, and positive threshold weight for \(1<\mu\le3\). Sections 1–8 below preserve the October 22 reasoning and then-unresolved tasks; the update in Section 9 supersedes those auxiliary open clauses without changing definitions (F1)–(F7).

**Outcome.** The statement below is **A: statement fixed**, with a **pass for well-posedness** and **open status uncertain for this exact newly chosen version**. The published conjecture remains supported as open in its source. Neither the source's numerical evidence nor its continued conjectural status proves that this particular moment-space completion is open. The distinction matters because we change the domain and do not assume a unique extremal curve.

## 1. Scope and primary references

The starting point is Berman–Elvang–Geiser–Lin, [arXiv:2412.13368v1](https://arxiv.org/html/2412.13368v1), especially Sections 2.1, 2.4–2.6 and 4.1–4.2. Equation references below refer to this pinned arXiv version. The [journal publication of 13 May 2026](https://doi.org/10.1007/JHEP05(2026)149) still describes a proposal, not a proved classification.

The physical setting is four-dimensional, non-gravitational scattering of identical massless real scalars at the order where unitarity gives positive spectral data. The reference mass-squared gap is one; massless pole terms are set to zero. We study only the coefficients constrained by twice-subtracted dispersion relations (2SDR), and normalize \(g_2=1\). We omit the unconstrained constant \(g_0\). Scalarless means that a positive dispersive representation has no spin-zero measure; it is not a statement that a microscopic theory contains no scalar particles.

**Chosen domain:** positive measures satisfying all of the formal 2SDR moment equations and crossing relations. This is not defined to be the set of actual analytic amplitudes. The source derives these equations from analytic amplitudes satisfying its strict Regge condition, Eq. (2.3), with \(n_0=2\). The converse, and especially its compatibility with the closures used here, is not assumed.

Scope labels: **candidate formalization** and **moment-space version of a source conjecture**. The domain change is neither established to be a restriction nor established to be equivalent to the source's amplitude space. Within the chosen domain, using all limiting maximizers weakens the separate unique-curve claim.

## 2. Complete coefficient and measure spaces

Let

\[
I=\{(m,n)\in\mathbb Z_{\ge0}^2: k(m,n)=2m+3n\ge2\},\qquad
V=\mathbb R^I.
\]

Give \(V\) its product topology. Write \(g=(g_{m,n})_{(m,n)\in I}\), where \(g_{m,n}\) denotes the source's \(g_{2m+3n;m,n}\) in Eq. (2.4). In particular, \(g_{1,0}=g_2\). Every independent coefficient at a given degree is included; for example, \(g_{3,0}\) and \(g_{0,2}\) are different coordinates at degree six.

For \(k\ge2\), define the homogeneous polynomial

\[
P_k(g;s,u)=\sum_{2m+3n=k}g_{m,n}
\bigl[s^2+u^2+(s+u)^2\bigr]^m
\bigl[-su(s+u)\bigr]^n
=\sum_{q=0}^k a_{kq}(g)s^{k-q}u^q.
\tag{F1}
\]

This builds full \(s,t,u\) crossing, with \(t=-s-u\), directly into the coordinates. No convergence of the formal sum over \(k\) is imposed.

Let \(J=\{2,4,6,\ldots\}\), and let \(p=(p_j)_{j\in J}\) be positive finite Borel measures on \([1,\infty)\) with total mass one. Define

\[
v_{j,n}=\begin{cases}
\dfrac{(j+n)!}{(j-n)!(n!)^2},&0\le n\le j,\\[3pt]
0,&n>j,
\end{cases}
\qquad
P_j(1+2z)=\sum_{n\ge0}v_{j,n}z^n,
\]

where \(P_j\) is the Legendre polynomial, and

\[
w_{j;kq}=\sum_{n=0}^q {k-n\choose q-n}
\bigl[\delta_{nq}+(-1)^{k-n}\bigr]v_{j,n}.
\tag{F2}
\]

These are the \(D=4\) kernels of source Eq. (2.46) and Appendix B. A pair \((g,p)\) is **feasible** when \(g_{1,0}=1\), \(\sum_jp_j([1,\infty))=1\), and, for every integer \(k\ge2\) and \(0\le q\le k-2\),

\[
\sum_{j\in J}\int_1^\infty y^{2-k}|w_{j;kq}|\,dp_j(y)<\infty,
\qquad
a_{kq}(g)=\sum_{j\in J}\int_1^\infty y^{2-k}w_{j;kq}\,dp_j(y).
\tag{F3}
\]

All equations use a single common family of measures. This is not a collection of separately solvable finite truncations. Source Eq. (2.45) becomes (F3) on writing \(dp_j(y)=y^{-3}\rho_j(dy)\); this notation includes atoms. Since \(w_{j;2,0}=2\) and source Eq. (2.38) gives \(g_2=a_{20}/2\), total probability one is precisely the chosen normalization.

Let \(C_0\subset V\) be the coefficient projection of the feasible pairs, and define

\[
C=\overline{C_0}^{\,V}.
\tag{F4}
\]

The closure includes coefficientwise limits even when no limiting spectral measure exists. It can therefore retain contributions escaping to arbitrarily large mass or spin. This is intentional; it is not a hidden assertion of spectral compactness.

## 3. Threshold optimization and the exact question

For each real \(\mu>1\), restrict feasible measures to the form

\[
p=b\,\delta_{(j,y)=(2,1)}+r,
\quad b\in[0,1],\quad r\ge0,
\quad\operatorname{supp}r\subset J\times[\mu,\infty).
\tag{F5}
\]

Here \(y\) and \(\mu\) are mass-squared ratios. The second threshold is a lower bound on the remaining support, not a requirement that a state occur exactly at \(\mu\). There are no other states at \(y=1\). The value \(b=0\) is allowed for feasibility and normalization; positivity of the optimum will be a conclusion, not an assumption. The source's spin-two coupling objective at unit mass is \(b=|\lambda_2|^2/g_2\).

Define

\[
G_\mu=\{(g,b)\in V\times[0,1]:
\text{there is a feasible }p\text{ satisfying (F5)}\},
\quad K_\mu=\overline{G_\mu}^{\,V\times[0,1]},
\]

\[
\beta_\mu=\sup\{b:(g,b)\in G_\mu\},
\qquad
E_\mu=\{g:(g,\beta_\mu)\in K_\mu\}.
\tag{F6}
\]

The supremum is well defined: Section 4 supplies a point in every \(G_\mu\), and \(0\le b\le1\). The **augmented** closure matters: taking closure of coefficient vectors alone would discard which atom weights approached the optimum. Since the product is countable and metrizable, \(E_\mu\) is exactly the set of finite coefficientwise limits of feasible sequences whose \(b\) tends to \(\beta_\mu\). No exact maximizing measure is assumed to exist.

For \(\lambda\ge1\), define the normalized mass scaling

\[
(S_\lambda g)_{m,n}=\lambda^{2-(2m+3n)}g_{m,n}.
\tag{F7}
\]

The factor \(\lambda\) rescales mass squared. It is accompanied by an overall amplitude normalization that restores \(g_2=1\).

**Candidate conjecture.** With precisely (F1)–(F7):

\[
\boxed{\quad
\text{For every }\mu>1,\quad \beta_\mu>0\quad\text{and}\quad E_\mu\ne\varnothing;
\qquad
C=\overline{\operatorname{conv}}^{\,V}
\{S_\lambda e:\mu>1,\ \lambda\ge1,\ e\in E_\mu\}.
\quad}
\tag{CH-M}
\]

The convex hull means finite convex combinations, followed by product closure. The exhaustion equality is equivalently the requirement that every \(g\in C\), finite coordinate set \(F\subset I\), and \(\varepsilon>0\) admit a finite convex combination of these generators agreeing with \(g\) to within \(\varepsilon\) on every coordinate in \(F\). The endpoints \(\mu=1\), \(\mu=\infty\), and infinite mass scaling are included only when such limits exist, through the outer closure. There is no exchange of a spin cutoff, a derivative cutoff, and an optimization limit in this definition.

This uses **all limiting maximizers**. It does not say that \(E_\mu\) is a singleton, a differentiable curve, an actual amplitude, or the coefficients of a measure attaining the optimum. Each of those is an additional strengthening. The source's numerical uniqueness motivates a possible singleton question, but it is not silently imposed here.

## 4. Checks already completed

These are deductions about the chosen formulation, not new claims of a solution of (CH-M).

**Coefficient completeness.** Equations (F1) and (F3) impose all 2SDR crossing relations without a choice of independent null basis. They determine the coefficients at each degree uniquely if a feasible measure is given. Indeed, a difference polynomial with all powers \(s^{k-q}\) of degree at least two absent has degree at most one in \(s\). Its \(s\leftrightarrow u\) symmetry also makes it degree at most one in \(u\). It then vanishes for \(k>2\); at \(k=2\), the only full-crossing invariant is proportional to \(s^2+t^2+u^2\), whose \(s^2\) coefficient fixes it.

**Nonempty base class and nonempty threshold feasibility.** An explicit witness is obtained by removing the scalar residue from

\[
A_{\mathrm{IST}}=\frac1{(1-s)(1-t)(1-u)},\qquad
A_0=\frac1{1-s}+\frac1{1-t}+\frac1{1-u}.
\]

At \(s=1\), with \(z=1+2u\), the positive spectral-residue function \(-\operatorname{Res}_{s=1}A_{\mathrm{IST}}\) is \(4/(9-z^2)\). Its spin-zero Legendre coefficient is

\[
c_0=\frac12\int_{-1}^1\frac4{9-z^2}\,dz=\frac23\log2.
\]

Thus \(A_{\mathrm{ss}}=A_{\mathrm{IST}}-c_0A_0\) has only even spins at least two. The remaining Legendre coefficients are positive: expand \(4/(9-z^2)\) as a positive series in \(z^{2n}\), each of which has a nonnegative even-Legendre expansion. Analyticity of this residue on a neighborhood of \([-1,1]\) gives exponential decay of the Legendre coefficients and the required spin moments. The function is crossing symmetric and satisfies the strict 2SDR Regge bound. Direct expansion gives

\[
g_2(A_{\mathrm{ss}})=\frac12-\frac23\log2>0.
\]

Its normalized coefficient vector lies in \(C_0\). Scaling its mass squared to \(\mu\) produces a point of \(G_\mu\) with \(b=0\). This proves neither \(\beta_\mu>0\) nor \(E_\mu\ne\varnothing\). The subtraction sign here is fixed directly by the residue and source Eq. (2.12); it is not copied from the plus sign displayed in the HTML rendering of Eq. (2.13).

**Scaling, convexity, and the easy inclusion.** Pushforward of every \(p_j\) under \(y\mapsto\lambda y\) proves (F7), preserves feasibility, and gives \(S_\lambda C\subset C\). Convex mixtures of feasible pairs prove that \(C_0\), hence \(C\), is convex. Since \(E_\mu\subset C\), the right side of (CH-M) is always contained in \(C\). The difficult direction is exhaustion of \(C\), together with positive optimal weight and existence of limiting maximizers. Also \(G_\nu\subset G_\mu\) for \(\nu\ge\mu\), hence \(\beta_\nu\le\beta_\mu\).

**A closure endpoint that is demonstrably present.** For any \(g\in C_0\), \(S_\lambda g\) tends as \(\lambda\to\infty\) to the normalized contact vector with \(g_2=1\) and every higher coordinate zero. This is a point of \(C\), not a zero amplitude. It is not in \(C_0\), because (F3) forces \(a_{40}=2\sum_j\int y^{-2}dp_j>0\) for any probability measure at finite masses. Thus raw feasibility and its closure are genuinely different here.

**A tempting counterexample that fails feasibility.** The single atom \(p=\delta_{(2,1)}\) has \(w_{2;4,0}=2\) and \(w_{2;4,2}=0\). It violates \(a_{42}=3a_{40}\), the first nontrivial crossing null equation, source Eq. (2.49). Thus a feasible point cannot have \(b=1\), although this calculation alone does not exclude \(\beta_\mu=1\) as an unattained supremum. The pure spin-two exchange amplitude in source Eq. (2.9) grows as \(s^2\) and fails the strict little-o condition. It must not be inserted as a feasible raw measure or an attained optimizer; whether its coefficient vector is a relevant limit is a separate issue.

**Not a convexity tautology.** General extreme-point or supporting-hyperplane theorems do not identify the special threshold-atom optimization sets \(E_\mu\) as a generating family. They optimize one particular spectral coordinate in specially restricted classes, not every linear functional on \(C\). No compactness of \(C\) has been assumed. Allowing all maximizers also does not make the hull equal to \(C\) by definition.

**Why the positive-optimum clause is essential.** If hypothetically \(\beta_\mu=0\) for every \(\mu>1\), then \(G_\mu=S_\mu C_0\times\{0\}\) and \(E_\mu=S_\mu C\). Taking \(\mu\downarrow1\) would make the hull equality automatic. Thus the explicit condition \(\beta_\mu>0\) rules out a genuine vacuous version of the claim. Also, \(E_\mu\) is a closed convex set, as the top slice of the closed convex set \(K_\mu\); its permitted size may be much larger than a single extremal curve.

**Concrete falsification routes.** A value of \(\mu\) with \(\beta_\mu=0\) or \(E_\mu=\varnothing\) refutes the first clause. A vector \(g\in C\) outside the asserted hull refutes the second. Equivalently, separation in the locally convex product space supplies a continuous linear functional depending on finitely many coefficients that strictly separates such a \(g\) from the closed hull. A finite-order numerical discrepancy is only a lead until the full feasible object and rigorous separation are established.

## 5. Well-posedness audit

| Item | Result |
| --- | --- |
| Objects, dimension, gap, normalization | Fixed in Sections 1–2; the unit gap is a lower bound, not required spectral saturation. |
| Scalarless meaning and unitarity level | Positive even-spin measures with spin zero absent; no nonlinear elastic-unitarity claim. |
| All orders and all spins | One measure family satisfies (F3) for every indicated pair; no spin cutoff. |
| Integrability | Absolute finiteness is imposed for every kernel actually used. |
| Crossing and coefficient degeneracies | All independent \((m,n)\) coordinates retained and full crossing built into (F1). |
| Topology and endpoints | Product topology, augmented threshold closure, finite convex combinations then closure. |
| Threshold and extremum | Exact support condition (F5); supremum defined on raw feasible pairs; all near-maximizer cluster points included. |
| Nonvacuity | \(C_0\) and all \(G_\mu\) explicitly nonempty; positive optimum and cluster-point existence remain conclusions. |
| Proof and counterexample criteria | Given by (CH-M), its finite-coordinate approximation criterion, and the falsification routes above. |

**Verdict: pass; precision A.** Remaining mathematical difficulties such as compactness, analytic realization, and uniqueness are identified propositions, not missing definitions. Analytic realization is outside the conclusion; it cannot be claimed as a consequence without a further theorem.

## 6. Open audit as of 2026-10-22

The source labels the scalarless hull statement a conjecture in Section 4.2. Section 4.1 supplies numerical maximization and coefficient-uniqueness evidence; Section 2.6 describes both derivative and spin truncations. These do not prove the infinite set equality or (F6) compactness. The May 2026 published abstract retains the proposal. Targeted searches by title, arXiv identifier, scalarless convex hull, and proof found no primary-source proof or counterexample of the full hull statement.

A relevant established baseline is Berman–Geiser, [arXiv:2412.17902v2](https://arxiv.org/abs/2412.17902v2), published as [JHEP 06 (2025) 168](https://doi.org/10.1007/JHEP06(2025)168). It proves sequential mass and spin constraints for a class with discrete masses and finitely many spins at each mass level. That is not a classification of the coefficient hull, and its extra spectral hypotheses do not cover all of our measures, including the explicit infinite-spin witness. Its existence prevents treating the source's earlier promise of an analytic spectral theorem as a currently open subproblem.

**Source-level status:** supported open after this screen, with the usual limitation that a literature search is not a proof of nonexistence of a result.

**Exact (CH-M) status:** **uncertain, no resolution located**. This audit establishes a coherent and nontrivial question. It does not transfer open status automatically across the changed domain, closure, and all-maximizer prescription. Before admission, one should check the moment-space statement against exact positivity-region results and ask whether the augmented closure plus all-order crossing already supplies the needed compactness or a counterexample. This is a completed audit with an uncertain conclusion, not a claim that every audit must certify openness.

## 7. Relation to the stronger original reading

Keep the broad target **B**: actual analytic amplitudes, satisfying source Section 2.1, generated by mass scalings of a unique extremal amplitude at each threshold. A proof of (CH-M) alone would not prove this reading. It leaves four substantive bridges:

1. Identify the coefficient closure of actual amplitudes with \(C\), or prove enough approximation in the required spectral sectors. All formal moment equations do not by themselves provide a cited converse analytic-reconstruction theorem.
2. Relate maximizing over actual amplitudes to \(\beta_\mu\), retaining the marked threshold atom under approximation.
3. Prove that each \(E_\mu\) is a singleton, and, if required, realized by an actual amplitude rather than only a coefficient limit.
4. Fix the topology intended for the amplitude-level classification and prove its compatibility with coefficient closure and endpoint limits.

The unique-curve reading is stronger than our all-maximizer conclusion only after the model-space relation is settled. Across different model spaces, there is no unproved blanket implication in either direction. The all-maximizer choice also gives no constructive formula for generators, so it earns less direct predictive credit than an explicit unique extremal family.

## 8. Current significance and next research step

| Version | Precision | Physics primary; range; confidence | Mathematics primary; range; confidence |
| --- | --- | --- | --- |
| Exact (CH-M) moment-space classification | A | Tier 2 lower; Tier 2 lower–upper; medium | Tier 2 lower; Tier 2 lower–upper; medium |
| Broad actual-amplitude / unique-curve target retained from the screening | B | Tier 2 upper †; Tier 2 lower–upper; low | Tier 2 lower †; Tier 2 lower–upper; low |

For (CH-M), an affirmative resolution supplies a generating description of the full chosen crossing-constrained positivity region. This is substantial structure for the EFT bootstrap and an infinite positive-moment classification. The rating counts the remaining classification beyond established dispersive bounds and numerical evidence. It does not count construction of microscopic UV theories, full nonperturbative unitarity, a supersymmetric correspondence, or an explicit solution for the extremal family. These are not consequences of (CH-M). The downward primary-physics change from the broad screening reflects the exact scope and loss of unique-amplitude content, not a penalty for using a mathematical formulation. No announced-resolution baseline is used, so no double-dagger marker applies.

A negative outcome should be evaluated by mechanism: a finite-coordinate counterexample to exhaustion would substantially change the proposed EFT geometry; failure only of cluster-point attainment could instead expose a topological completion issue. They should not automatically receive the affirmative classification's significance.

The most useful next work is to prove uniform bounds on finitely many coefficient coordinates for near-maximizing measures at fixed \(\mu\), then extract a diagonal subsequence. In parallel, establish a positive \(b\) witness for every \(\mu>1\), or determine its actual attainable range. These address (CH-M)'s first clause without assuming the hull. A numerical search should use increasing derivative and spin control only to discover rigorous candidate inequalities or counterexamples, not treat convergence at several truncations as an all-orders certificate.

## 9. Admission update of 2026-10-23

The [second admission audit](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/broad-expansion-second-admission-audit-2026-10-23.md) admits [#102](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/problems/102-scalar-eft-moment-convex-hull.md) at A / Pass / Status uncertain, with physics and mathematics both Tier 2 lower. The dossier includes independently checked local deductions from the fixed moment equations:

- Degree-four crossing bounds `E[(j(j+1)/y)^2] ≤ 64`; higher-order coercive crossing polynomials bound all coefficient coordinates. Consequently `C` is compact, `K_mu` is compact and every `E_mu` is nonempty.
- The scalar-subtracted DBI spectral data give `beta_mu ≥ 4/(3π²) > 0` for every `1 < mu ≤ 3`.

Thus limiting-maximizer existence is no longer an open task. The remaining proposition is positive threshold weight for arbitrary `mu > 3`, together with the convex-hull exhaustion equality. It is equivalent to (CH-M) using these deductions. Neither a maximizing spectral measure, actual-amplitude reconstruction nor uniqueness of a generator is proved. The actual-amplitude/unique-curve parent remains B. The October 22 primary physics estimate for the precise moment version is retained, but now counts only the remaining content beyond these checks.
