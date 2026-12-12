# Positive threshold weight at every finite gap

Status: a complete construction relative to the cited analytic crossing identity and partial-wave positivity theorem; not independently reviewed. The construction proves the first clause of (CH-M-rem). It does not identify an optimizer or prove convex-hull exhaustion.

## Result

For every real \(\mu>1\), the measure class (F1)–(F7) contains a probability measure with an isolated positive spin-two atom at \(y=1\) and all remaining support at \(y\ge\mu\). Consequently

\[
\boxed{\beta_\mu>0\qquad(\mu>1).}
\]

The useful operation is to multiply a positive, crossing-symmetric zero-subtraction amplitude by \(s^2+t^2+u^2\), and then remove its spin-zero measure. This differs from removing the light scalar first and rescaling the next mass to one, which is the operation studied in Section 5.5 of the pinned scalar-bootstrap reference.

## Source

* Cheung, Hillman and Remmen, [*Uniqueness Criteria for the Virasoro-Shapiro Amplitude*, arXiv:2408.03362v2](https://arxiv.org/html/2408.03362v2), equations (2), (6)–(9), give the crossing identity and residue family used below. The local source is [arxiv-2408.03362v2.tex](reference/arxiv-2408.03362v2.tex), obtained from `https://arxiv.org/src/2408.03362v2`. Its internal filename was `VS_bootstrap_v3.tex`; the downloaded arXiv version is v2.
* Mansfield and Spradlin, [*On Unitarity of the Hypergeometric Amplitude*, arXiv:2409.09561v2](https://arxiv.org/abs/2409.09561v2), Theorem 7 in the subsection “Even Coefficients,” supplies an all-level positivity theorem. The local source is [arxiv-2409.09561v2.tex](reference/arxiv-2409.09561v2.tex), obtained from `https://arxiv.org/src/2409.09561v2`; the theorem's source label is `theorem6` because a preceding conjecture shares its counter.

The first paper's Figure 1 only checks positivity through level 30. Its numerical observation alone is not used as an all-level certificate. The second paper's theorem, with the explicit parameter substitution below, closes that issue. The original unit input files have not been changed.

## Crossing family

Fix a parameter \(\ell>0\), which is unrelated to the mass-scaling parameter in (F7). Set

\[
y_N=1+\frac N\ell,\qquad
R_N(u)=\left[\frac{((1+\ell)/2+\ell u)_N}{((1+3\ell)/2)_N}\right]^2,
\qquad N=0,1,2,\ldots.
\]

The cited identity equates the dual-resonance sum

\[
M_\ell(s,u)=\sum_{N=0}^\infty R_N(u)
\left(\frac1{y_N-s}+\frac1{y_N+s+u}\right)
\tag{1}
\]

with the manifestly symmetric expression in equation (9) of Cheung–Hillman–Remmen, with their \(\lambda=\ell\) and \(\rho=0\). In particular, \(M_\ell\) is fully crossing symmetric for \(s+t+u=0\) and has no massless pole. Their index is \(n=N+1\).

The series converges normally in a neighborhood of \((s,u)=(0,0)\). Indeed, for fixed \(\ell>0\), the gamma-ratio asymptotic gives

\[
R_N(u)=O\bigl(N^{-2\ell+2\ell\operatorname{Re}u}\bigr)
\]

uniformly for \(u\) in a sufficiently small compact neighborhood of zero, while both denominators in (1) are \(O(N^{-1})\). Thus the sum and every fixed derivative may be evaluated termwise near the origin. This normal convergence, rather than a claim about an ultraviolet contour, will justify the moment identities.

## Positivity

At the mass \(y_N\), introduce \(z=1+2u/y_N\). The numerator of the square root of \(R_N\) becomes

\[
Q_{N,\ell}(z)=\left(\frac{1-N+(N+\ell)z}{2}\right)_N.
\tag{2}
\]

Mansfield–Spradlin's bosonic residue, as a polynomial in the physical angular variable, is proportional by a positive factor to

\[
\left[\frac{N-3m^2}{2}z+\frac{m^2-N}{2}+r+1\right]_N.
\]

Use

\[
m^2=-\frac\ell3,\qquad r=\frac{\ell-3}{6}.
\tag{3}
\]

This gives (2) exactly. The denominator in their normalization is \((r+1)_N=((\ell+3)/6)_N>0\). Their kinematic condition \(N\ge3m^2\) holds, and

\[
2r+m^2+1=0,\qquad
2m^2+r=-\frac{\ell+1}{2}\le-\frac12<-\frac1{\sqrt6}.
\]

Theorem 7 therefore proves nonnegative Legendre coefficients for \(N+j\) even in four dimensions. The other coefficients vanish because \(Q_{N,\ell}(-z)=(-1)^NQ_{N,\ell}(z)\). The case \(N=0\) is the constant polynomial one. Hence every \(Q_{N,\ell}\), and therefore every normalized square root of \(R_N\), has nonnegative Legendre coefficients.

Products of Legendre polynomials have nonnegative linearization coefficients:

\[
P_a(z)P_b(z)=\sum_c(2c+1)
\begin{pmatrix}a&b&c\\0&0&0\end{pmatrix}^{\!2}P_c(z).
\]

It follows that \(R_N\) has only nonnegative even-spin coefficients.

Now define

\[
A_\ell(s,t,u)=(s^2+t^2+u^2)M_\ell(s,t,u).
\]

Its residue at \(s=y_N\) is

\[
H_N(u)=2(y_N^2+y_Nu+u^2)R_N(u)
=y_N^2\left(\frac53P_0(z)+\frac13P_2(z)\right)R_N(u)
=\sum_{j\text{ even}}h_{N,j}P_j(z).
\tag{4}
\]

The same product identity proves \(h_{N,j}\ge0\); only finitely many spins \(j\le2N+2\) occur at each level. At \(N=0\), equation (4) is exactly

\[
H_0(u)=\frac53P_0(1+2u)+\frac13P_2(1+2u).
\tag{5}
\]

## Absolute moment convergence

For fixed derivative order \(a\), the gamma ratio and its logarithmic derivatives give

\[
R_N^{(a)}(0)=O\bigl(N^{-2\ell}(1+\log N)^a\bigr).
\]

Therefore

\[
H_N^{(a)}(0)=O\bigl(N^{2-2\ell}(1+\log N)^a\bigr).
\tag{6}
\]

Since all \(h_{N,j}\) are nonnegative, differentiation of (4) at zero implies

\[
\sum_jh_{N,j}v_{j,a}=\frac{y_N^a}{a!}H_N^{(a)}(0)
=O\bigl(N^{a+2-2\ell}(1+\log N)^a\bigr).
\]

For every kernel in (F2), the triangle inequality and \(a\le q\le k-2\) now give

\[
\begin{aligned}
\sum_{N,j}y_N^{-k-1}h_{N,j}|w_{j;kq}|
&\le\sum_{a=0}^q C_{kq,a}
\sum_N y_N^{-k-1}\sum_jh_{N,j}v_{j,a}\\
&<\infty,
\end{aligned}
\tag{7}
\]

because the summands are bounded by constants times \(N^{a+1-k-2\ell}(1+\log N)^a\), and the worst exponent is \(-1-2\ell<-1\). In particular, the unnormalized dispersive mass is finite:

\[
\sum_{N,j}\frac{h_{N,j}}{y_N^3}
=2\sum_{N=0}^\infty\frac{R_N(0)}{y_N}
=M_\ell(0,0)<\infty.
\tag{8}
\]

## All-order crossing moment identity

This step does not require a converse analytic reconstruction theorem or an unproved Regge estimate. At fixed \(u\), write \(\sigma_2(s,u)=2(s^2+su+u^2)\). For each individual mass \(y\), polynomial division gives

\[
\sigma_2(s,u)\left(\frac1{y-s}+\frac1{y+s+u}\right)
=\sigma_2(y,u)\left(\frac1{y-s}+\frac1{y+s+u}\right)-2(2y+u).
\tag{9}
\]

The last term is independent of \(s\). Consequently every coefficient with \(s\)-degree at least two in a summand of \(A_\ell\) is exactly the corresponding coefficient obtained from its residue \(H_N(u)\). The normal convergence of (1) permits termwise coefficient extraction before this identity is applied. It is unnecessary, and for small \(\ell\) would be incorrect, to sum the three terms on the right of (9) as separate functions without subtractions.

Expanding both propagators and the Legendre polynomial shows that the coefficient of \(s^{k-q}u^q\), for \(q\le k-2\), is

\[
a_{kq}(A_\ell)=\sum_{N,j} y_N^{-k-1}h_{N,j}w_{j;kq}.
\tag{10}
\]

Equation (7) proves absolute convergence. Full crossing of \(A_\ell\) supplies the coefficient vector in (F1).

## Scalar removal and normalization

Remove every \(j=0\) residue and its crossing-symmetric scalar-exchange coefficient sequence. For each mass, this sequence is the degree-at-least-two part of

\[
h_{N,0}\left(\frac1{y_N-s}+\frac1{y_N-t}+\frac1{y_N-u}\right).
\]

At every fixed degree \(k\ge2\), this scalar subtraction converges absolutely by (8) and \(y_N\ge1\). Thus it is a legitimate subtraction of formal crossing sequences, even if a sum of unsubtracted constant terms does not converge. Each scalar exchange separately satisfies (10); removing it preserves every moment identity.

Set

\[
Z_\ell=\sum_{N=0}^\infty\sum_{j\ge2,\ j\text{ even}}\frac{h_{N,j}}{y_N^3}.
\]

Equations (5) and (8) imply

\[
\frac13\le Z_\ell\le M_\ell(0,0)<\infty.
\]

Divide the scalar-subtracted coefficient vector by \(Z_\ell\), and define

\[
p_j=\frac1{Z_\ell}\sum_{N=0}^\infty\frac{h_{N,j}}{y_N^3}\delta_{y_N},
\qquad j=2,4,6,\ldots.
\tag{11}
\]

This is one common family of positive finite Borel measures of total mass one. Equations (7) and (10) prove every requirement in (F3), and the \(k=2,q=0\) equation gives \(g_2=1\).

At \(y_0=1\), equation (5) leaves only spin two after scalar removal, with normalized weight

\[
b_\ell=\frac1{3Z_\ell}\ge\frac1{3M_\ell(0,0)}>0.
\tag{12}
\]

All other states have \(y_N\ge y_1=1+1/\ell\). For the prescribed \(\mu>1\), take \(\ell=1/(\mu-1)\). Then (11) belongs to the raw class defining \(G_\mu\), with \(b=b_\ell>0\). This proves the result without passage to a closure or an interchange of truncation and optimization.

## A numerical-free bound near the unit gap

At \(\ell=1\), the explicit expressions simplify to \(y_N=N+1\) and \(R_N(0)=(N+1)^{-2}\). Thus \(M_1(0,0)=2\zeta(3)\). Scalar removal discards at least the light scalar weight \(5/3\), so

\[
Z_1\le2\zeta(3)-\frac53,\qquad
b_1\ge\frac1{6\zeta(3)-5}=0.4520097989\ldots.
\]

The elementary integral estimate

\[
\zeta(3)=1+\frac18+\sum_{n=3}^\infty\frac1{n^3}
<1+\frac18+\int_2^\infty x^{-3}\,dx=\frac54
\]

gives the rational, strict bound

\[
\boxed{\beta_\mu>\frac25\qquad(1<\mu\le2).}
\tag{13}
\]

This bound uses one fixed full measure, not a derivative truncation or an endpoint interchange. The numerical value is only descriptive; the rational inequality is sufficient for applications.

## Remaining question

The witness is not asserted to maximize \(b\), and its coefficient vector is not asserted to belong to \(E_\mu\). The exhaustion clause of (CH-M-rem) remains independent. The exact construction is useful as a source of feasible points with controlled gaps, and the newly imported positivity theorem makes the arbitrary-gap auxiliary clause available as an established input for subsequent exploration, subject to the requested future independent review.
