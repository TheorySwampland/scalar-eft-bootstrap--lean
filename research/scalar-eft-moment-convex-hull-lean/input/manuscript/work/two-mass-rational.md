# Two-mass rational construction

Status: explicit feasible family and a restricted decomposition obstruction, derived 2026-11-02. This note preserves the initial route and its then-open endpoint gap. The subsequent extreme-ray construction in [finite-mass-endpoint.md](finite-mass-endpoint.md), combined with [hull-geometry.md](hull-geometry.md), resolves the hull question without assuming the missing endpoint bound.

## Construction

Fix a mass-squared ratio \(M>1\), put \(s+t+u=0\), and define

\[
A_M(s,t,u)=\frac1{(M-s)(1-t)(1-u)}+\frac1{(1-s)(M-t)(1-u)}+\frac1{(1-s)(1-t)(M-u)}.
\]

This amplitude is crossing symmetric and has poles only at masses squared \(1\) and \(M\). For fixed generic \(u\), each summand is \(O(s^{-2})\) at large \(s\). The positive residue at a pole means the coefficient of \((y-s)^{-1}\), equivalently minus the complex residue in \(s\).

At \(s=1\), use \(z=1+2u\). The residue is

\[
R_1(z)=\frac4{M+2}\left[\frac3{9-z^2}+\frac{2M+1}{(2M+1)^2-z^2}\right].
\]

At \(s=M\), use \(z=1+2u/M\). The residue is

\[
R_M(z)=\frac4{M^2}\frac1{(1+2/M)^2-z^2}.
\]

Both are positive sums of functions \((a^2-z^2)^{-1}\) with \(a>1\). Their power series in \(z^2\) have strictly positive coefficients. Since every monomial \(z^{2n}\) has a nonnegative even-Legendre expansion, and the coefficient of \(P_{2n}\) is positive, each even Legendre coefficient of both residues is strictly positive. The poles are outside a neighborhood of \([-1,1]\), so the Legendre coefficients decay exponentially and all spin moments are finite.

Let

\[
c_1=\frac12\int_{-1}^{1}R_1(z)\,dz
=\frac2{M+2}\log\frac{2(M+1)}M,
\qquad
c_M=\frac12\int_{-1}^{1}R_M(z)\,dz
=\frac2{M(M+2)}\log(M+1).
\]

Subtract the scalar exchanges:

\[
\widetilde A_M=A_M-c_1\sum_{v\in\{s,t,u\}}\frac1{1-v}-c_M\sum_{v\in\{s,t,u\}}\frac1{M-v}.
\]

The result has no spin-zero residue and has strictly positive residue at every even spin \(j\ge2\) at both masses. Scalar subtraction leaves a crossing-symmetric rational amplitude satisfying the strict twice-subtracted bound: the added exchanges are \(O(1)\) at fixed crossed variable. Thus the usual fixed-variable contour calculation gives every equation (F3), with absolute integrability justified by exponential spin decay and finite mass support. One can equally obtain (F3) by expanding its rational partial fractions near the origin. This uses the forward derivation of dispersion relations, not an unproved reconstruction converse.

Writing \(R_y(z)=\sum_{j\ {m even}}r_{y,j}P_j(z)\), set

\[
N_M=\sum_{j\ge2}\left(r_{1,j}+M^{-3}r_{M,j}\right)
=R_1(1)-c_1+M^{-3}\bigl(R_M(1)-c_M\bigr)>0.
\]

Then the normalized formal coefficient vector of \(\widetilde A_M/N_M\) lies in \(C_0\), represented by

\[
p_j=\frac1{N_M}\left[r_{1,j}\delta_1+M^{-3}r_{M,j}\delta_M\right],\qquad j=2,4,\ldots.
\]

For reference,

\[
R_1(1)=\frac1{M+1}+\frac1{2M},\qquad R_M(1)=\frac1{M+1}.
\]

## Restricted decomposition obstruction

At the lower mass, the scalar-subtracted IST residue is proportional to \((9-z^2)^{-1}\), up to the removed spin-zero constant. In the constructed family, the residue also contains a nonzero pole term at \(z=\pm(2M+1)\).

Consequently the lower-mass spin sequence of \(\widetilde A_M\) cannot be the sum of a nonnegative multiple of the ssIST spin sequence and a contribution supported only at spin two. If it were, completeness of the Legendre expansion would imply that

\[
R_1(z)-\alpha\frac4{9-z^2}
\]

is a polynomial of degree at most two. Its poles at \(\pm(2M+1)\) cannot cancel for any \(\alpha\), a contradiction. This argument even rules out real coefficients rather than merely nonnegative coefficients.

Therefore this amplitude cannot be represented, at the level of its actual spectral measure, as a convex sum of:

* ssISTs supported individually at the two masses;
* scalarless amplitudes supported at those masses whose lower-mass residue has only spin two.

To turn this into a statement about coefficient vectors, one must justify recovery of the relevant lower-mass spin data from the complete coefficients, or work directly with a separating finite-coordinate polynomial. To turn it into a (CH-M) counterexample, one must additionally control generator limits as \(\mu\downarrow1\). The definitions do not currently imply that those limits reduce to ssISTs, so that step must not be assumed.

## Source boundary

The feasibility requirements and residue-to-measure normalization are exactly (F1)–(F7) in the local [formulation record](../input/scalar-eft-convex-hull-refinement-2026-10-22.md). The construction and restricted obstruction above are direct deductions; no novelty or complete refutation is claimed.

## Alternate family

An especially useful variant exchanges the multiplicities of the two masses:

\[
B_M(s,t,u)=\frac1{(1-s)(M-t)(M-u)}+\frac1{(M-s)(1-t)(M-u)}+\frac1{(M-s)(M-t)(1-u)}.
\]

Its two residue functions are

\[
R^{B}_1(z)=\frac4{(2M+1)^2-z^2},
\qquad
R^{B}_M(z)=\frac4{M(2M+1)}\left[\frac{1+2/M}{(1+2/M)^2-z^2}+\frac3{9-z^2}\right].
\]

The scalar residues are respectively

\[
c^{B}_1=\frac2{2M+1}\log\frac{M+1}M,
\qquad
c^{B}_M=\frac2{M(2M+1)}\log\bigl(2(M+1)\bigr).
\]

The same scalar subtraction and normalization produce a point of \(C_0\). The lower-mass spin tail is now purely the faster-decaying profile with poles at \(\pm(2M+1)\). Thus it cannot contain any positive multiple of the ssIST lower-mass spin profile: the ratio of their Legendre coefficients tends to zero as the even spin tends to infinity. This is stronger than the preceding linear-span obstruction, though it still requires control of the limiting generator family to refute (CH-M).

## Cone parameter

For two-mass rational data whose nonscalar residues have only the two crossed-channel pole pairs, write

\[
r_{1,j}=(2j+1)\bigl[A Q_j(3)+B Q_j(2M+1)\bigr],
\qquad
r_{M,j}=(2j+1)\bigl[C Q_j(1+2/M)+D Q_j(3)\bigr],
\]

for even \(j\ge2\). Here \(Q_j(a)=\frac12\int_{-1}^1P_j(z)/(a-z)\,dz\). The double residue at \((s,t)=(1,M)\) imposes

\[
B=MC.
\]

Indeed the lower-mass term is \((B/2)[(2M+1-z)^{-1}+(2M+1+z)^{-1}]\). Since \(z=-1-2t\) at \(s=1\), its mixed pole is \(B/[4(1-s)(M-t)]\). Computing in the opposite order gives \(MC/[4(1-s)(M-t)]\).

Positivity at arbitrarily large even spin implies \(A\ge0\) and \(C\ge0\), because the pole closest to \([-1,1]\) dominates each residue's Legendre tail. The remaining upper-mass condition is exactly

\[
D\ge-C\inf_{j\in\{2,4,\ldots\}}\frac{Q_j(1+2/M)}{Q_j(3)}.
\]

The endpoint analysis elsewhere in this research unit is responsible for proving which spin realizes this infimum and whether these parameters exhaust every formal two-mass solution. Those steps are not assumed in the construction above.

Define

\[
T(a)=\sum_{j\ge2,\ j\ {\rm even}}(2j+1)Q_j(a)=\frac{a}{a^2-1}-Q_0(a).
\]

The ssIST normalized spin-two weight is

\[
b_{\mathrm{IST}}=\frac{5Q_2(3)}{T(3)}=0.9597894516731925\ldots.
\]

If the above infimum is realized at spin two, the third boundary ray has \(A=0,C=1,D=-Q_2(a)/Q_2(3)\), where \(a=1+2/M\), \(b=1+2M\). Its normalized lower-mass spin-two weight is

\[
\frac{5M Q_2(b)}{M T(b)+M^{-3}\left[T(a)-Q_2(a)T(3)/Q_2(3)\right]}.
\]

At \(M=2\), its numerical value is \(0.9145433205509161\ldots\). The exact logarithmic inputs are

\[
Q_2(2)=\tfrac{11}{4}\log3-3,
\quad Q_2(3)=\tfrac{13}{2}\log2-\tfrac92,
\quad Q_2(5)=\tfrac{37}{2}\log(3/2)-\tfrac{15}{2}.
\]

These numbers were evaluated using `uv run --with mpmath python` at 50 decimal digits as exploration, not as a proof of a bound for the full cone.
