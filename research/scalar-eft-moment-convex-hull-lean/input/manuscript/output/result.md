# Result

The proposition **(CH-M-rem) is false under the specified definitions (F1)–(F7)**. Its positive-weight clause is true, but its convex-hull exhaustion clause fails.

This report assembles a complete argument from the exploration. **The result awaits independent review**, as required by [ENTRY.md](../ENTRY.md). No claim of literature priority is made. The original input and its definitions have not been altered.

More precisely, writing

\[
\mathcal U=\{S_\lambda e:\mu>1,\ \lambda\ge1,\ e\in E_\mu\},
\]

the results are

\[
\boxed{\beta_\mu>0\quad\text{for every finite }\mu>1,}
\qquad
\boxed{\exists h\in C_0:\quad h\notin\overline{\operatorname{conv}}^{\,V}\mathcal U.}
\]

The counterexample is an explicit rational, crossing-symmetric amplitude with positive even-spin spectral measures at the two masses squared \(1\) and \(100\). It uses infinitely many spins at each mass, which the specified measure class permits. Its exclusion from the hull treats all limiting maximizers, all mass scalings, and the outer coefficientwise closure.

## Proof map

| Claim | Derivation |
| --- | --- |
| Positive threshold weight at every finite gap; \(\beta_\mu>2/5\) for \(1<\mu\le2\) | [Positive witness](../work/positive-witness.md) |
| Explicit counterexample, all-spin positivity, normalization, and exact numerical enclosure | [Two-mass extreme ray](../work/finite-mass-endpoint.md) |
| Formal finite-mass reconstruction, exposed face, extremality, and exclusion from the closed hull | [Hull geometry](../work/hull-geometry.md) |
| Exact rational certificate for the counterexample's spin-two weight | [Certificate script](../work/finite-mass-endpoint.py) |
| Ancillary large-gap result \(\beta_\mu\to1/4\), with the pure spin-two coefficient limit | [Threshold endpoint](../work/threshold-obstruction.md) |
| Earlier feasible family and the abandoned decomposition route | [Two-mass construction](../work/two-mass-rational.md) |

## Counterexample

Let \(M>1\), \(s+t+u=0\), and define

\[
Q_j(z)=\frac12\int_{-1}^1\frac{P_j(t)}{z-t}\,dt,
\qquad
T(z)=\frac{z}{z^2-1}-Q_0(z),
\qquad z>1.
\]

Put \(a=1+2/M\), \(b=1+2M\), and \(q=Q_2(a)/Q_2(3)\). Start with

\[
B_M(s,t,u)=\sum_{\mathrm{cyc}}
\frac1{(1-s)(M-t)(M-u)}.
\]

Remove its scalar residues:

\[
\widehat B_M=B_M-c_1\sum_{v=s,t,u}\frac1{1-v}
-c_M\sum_{v=s,t,u}\frac1{M-v},
\]

where

\[
c_1=\frac2{2M+1}\log\frac{M+1}{M},
\qquad
c_M=\frac2{M(2M+1)}\log[2(M+1)].
\]

Also set

\[
\widehat I_M=
\frac1{(M-s)(M-t)(M-u)}
-\frac{2\log2}{3M^2}\sum_{v=s,t,u}\frac1{M-v},
\]

and define

\[
\mathcal F_M=\widehat B_M-
\frac{3M}{2M+1}(1+q)\widehat I_M.
\tag{1}
\]

Although (1) involves a subtraction, its actual nonscalar residues are nonnegative. With \(c=4/[M(2M+1)]\), they are

\[
r_{1,j}=(2j+1)McQ_j(b),
\qquad
r_{M,j}=(2j+1)c[Q_j(a)-qQ_j(3)],
\qquad j=2,4,\ldots.
\tag{2}
\]

Every lower-mass residue is positive. At the higher mass, the spin-two residue vanishes and every higher even-spin residue is positive. The key inequality follows from the Legendre differential equation: \(Q_j(z)/Q_2(z)\) strictly decreases for \(z>1\), when \(j>2\). Indeed,

\[
W=(z^2-1)(Q_j'Q_2-Q_2'Q_j),
\quad W'=[j(j+1)-6]Q_jQ_2>0,
\quad W(\infty)=0.
\]

Thus \(W<0\), and \(a<3\) gives \(Q_j(a)>qQ_j(3)\). All residue functions have their angular poles outside \([-1,1]\); their Legendre coefficients decay exponentially. The rational amplitude is crossing symmetric and satisfies the twice-subtracted moment equations by direct partial-fraction expansion, with every absolute convergence condition satisfied.

Define

\[
d_M=MT(b)+M^{-3}[T(a)-qT(3)],
\qquad N_M=cd_M>0.
\]

The degree-at-least-two coefficients of \(\mathcal F_M/N_M\) give a point \(h_M\in C_0\), with the single common family of probability measures

\[
p_j=\frac{r_{1,j}}{N_M}\delta_1
+\frac{r_{M,j}}{M^3N_M}\delta_M.
\tag{3}
\]

For the counterexample take \(h=h_{100}\). Its light spin-two weight is

\[
p_2(\{1\})=
\frac{5M Q_2(1+2M)}{MT(1+2M)+M^{-3}[T(1+2/M)-qT(3)]}
\quad(M=100).
\]

The exact certificate proves

\[
\frac{3113}{10000}<p_2(\{1\})<\frac{3114}{10000}<\frac25.
\tag{4}
\]

The decimal value is approximately \(0.3113217769451884\). The proof uses rational enclosures of logarithms, rather than this rounded value.

## Why the point is extreme in the full body

The forward coefficients determine a Hausdorff probability measure \(\nu_g\) on \(x=y^{-2}\in[0,1]\), with

\[
\int x^\ell\,d\nu_g=\frac12a_{2\ell+2,0}(g).
\]

This remains true on \(C\); an atom at zero accounts for possible mass escape. The continuous finite-coordinate functional

\[
L_M(g)=\int(x-1)^2(x-M^{-2})^2\,d\nu_g(x)
\tag{5}
\]

is nonnegative on \(C\). Its zero set is an exposed face with mass support confined to \(\{1,M\}\). The integrand is positive at zero, so this face has no mass escape.

The baseline uniform bounds on all moments of \(X=j(j+1)/y\) imply that every point of this face has a raw feasible measure. In fact, forward-marginal convergence makes \(y\) tight; the \(X\)-bounds then make spin tight, and higher \(X\)-moments give uniform integrability of every kernel in (F3).

The formal equations themselves reconstruct all finite-mass data as rational amplitudes. If the allowed masses are \(a_1,\ldots,a_n\), set \(D(z)=\prod_i(a_i-z)\) and

\[
H_i(u)=\sum_jp_j(\{a_i\})P_j(1+2u/a_i),
\]

initially as a formal Taylor series. Equations (F2)–(F3) say that

\[
A(s,u)-\sum_i a_i^3H_i(u)
\left[\frac1{a_i-s}+\frac1{a_i+s+u}\right]
\]

has degree at most one in \(s\). Therefore \(D(s)D(t)D(u)A\) is a symmetric polynomial of degree at most \(n\) in \(s^2+t^2+u^2,stu\). Its rational residues also imply exponential spin decay and uniqueness of the finite-mass spectral representation. This argument supplies the required reconstruction in this face directly from the formal contract; it assumes no general reconstruction theorem.

For masses \(1,M\), every scalarless point in the face consequently has residues

\[
r_{1,j}=(2j+1)[A Q_j(3)+MC Q_j(b)],
\qquad
r_{M,j}=(2j+1)[C Q_j(a)+D Q_j(3)].
\tag{6}
\]

The factor \(M\) follows by matching the double residue at \((s,t)=(1,M)\). Positivity at arbitrarily large even spin implies \(A,C\ge0\); positivity of the heavy spin-two residue implies \(D+Cq\ge0\).

At \(h_M\), both \(A\) and \(D+Cq\) vanish. Any convex decomposition in the face must preserve these zeros, so each constituent is on the ray \(A=0,D=-Cq\). Normalization fixes its remaining parameter. Thus \(h_M\) is extreme in this face and, because (5) defines a face, extreme in \(C\).

## Why no generator sequence approaches the point

A separate explicit feasible measure gives

\[
\beta_2\ge\frac1{6\zeta(3)-5}>\frac25.
\tag{7}
\]

For this measure the first residue, after multiplication by \(s^2+t^2+u^2\), has scalar weight \(5/3\) and spin-two weight \(1/3\); the full pre-subtraction normalization is \(2\zeta(3)\), and the next mass squared is two. Removing all scalars yields (7). The elementary estimate \(\zeta(3)<5/4\) establishes the strict rational bound. Its complete construction is in [positive-witness.md](../work/positive-witness.md).

Suppose \(S_{\lambda_n}e_n\to h\), with \(e_n\in E_{\mu_n}\). The augmented-closure definition allows a diagonal sequence of raw feasible measures with the same coefficient limit and marked weights \(b_n-\beta_{\mu_n}\to0\). Their marked atoms are at \((2,\lambda_n)\); their remainders have \(y\ge\lambda_n\mu_n\).

Because \(h\) belongs to the no-escape face, these measures have a raw weak limit representing \(h\). Their lower support bound and the positive mass of \(h\) at one force \(\lambda_n\to1\). Pass to a subsequence where \(\mu_n\) converges in \([1,\infty]\).

* A finite limit greater than one would leave only spin two at the lower mass, contradicting the positive spin-four weight in (2).
* An infinite limit would force all remaining probability to escape unless \(b_n\to1\). The latter gives a pure spin-two atom, also incompatible with (3).
* A limit equal to one gives \(b_n\ge2/5+o(1)\) by (7) and monotonicity. The marked atom survives, so the unique raw measure of \(h\) would satisfy \(p_2(\{1\})\ge2/5\), contradicting (4).

Thus \(h\notin\overline{\mathcal U}\). Finally, compactness of \(C\) makes \(\overline{\mathcal U}\) compact. Every point of its closed convex hull is a probability barycenter on that compact set. An extreme point of \(C\) can have such a representation only if it belongs to the set itself. Since \(h\) is extreme and does not belong, it lies outside the proposed closed convex hull.

This proves failure of exhaustion. A finite-coordinate separating functional exists by separation in the product topology; this exploration proves exclusion through extremality and compactness rather than constructing that functional explicitly.

## Positive weight and the large-gap endpoint

For arbitrary \(\mu>1\), the [positive-witness derivation](../work/positive-witness.md) takes \(\ell=1/(\mu-1)\) and the crossing family with masses and residues

\[
y_N=1+N/\ell,
\qquad
R_N(u)=\left[\frac{((1+\ell)/2+\ell u)_N}{((1+3\ell)/2)_N}\right]^2.
\]

Multiplication by \(s^2+t^2+u^2\), followed by scalar removal, leaves an isolated positive spin-two atom at one and no remaining support below \(\mu\). The derivation imports the analytic crossing identity of Cheung–Hillman–Remmen and maps an all-level partial-wave positivity theorem of Mansfield–Spradlin to these residues. It proves all absolute moment conditions explicitly. Both version-pinned author sources are retained under [work/reference](../work/reference/).

The [endpoint derivation](../work/threshold-obstruction.md) further obtains

\[
\beta_\mu\ge\frac14\quad(\mu>1),
\qquad
\lim_{\mu\to\infty}\beta_\mu=\frac14,
\]

and convergence of every choice \(e_\mu\in E_\mu\) to normalized pure spin-two exchange in coefficient space. These ancillary conclusions are not needed to refute the hull equality.

## Verification and scope

The exact arithmetic certificate was executed successfully. It uses only Python integer and rational arithmetic and can be rerun with

```sh
uv run research/scalar-eft-moment-convex-hull/work/finite-mass-endpoint.py
```

Feasibility and generator exclusion are all-order arguments. They do not depend on a numerical spin cutoff, derivative cutoff, assumed unique optimizer, or an interchange of optimization and projection. The counterexample is in the precise formal positivity class of the task; no assertion about full nonlinear unitarity or microscopic ultraviolet completion is needed.

The research objective is resolved by the argument above, subject to independent review. A useful follow-up is to extract an explicit finite-coordinate separator and study revised generator families that include the additional finite-mass extreme rays.
