# Two-mass extreme ray

Status: the explicit rational amplitude, positivity at every spin, and numerical inequalities below have complete arguments. Extremality in the full formal coefficient body additionally uses the finite-mass reconstruction lemma developed in [hull-geometry.md](hull-geometry.md). All conclusions are subject to the unit's eventual independent review. Definitions are exactly (F1)–(F7) in the [formulation record](../input/scalar-eft-convex-hull-refinement-2026-10-22.md).

## Residue parameter

Write

\[
Q_j(z)=\frac12\int_{-1}^1\frac{P_j(t)}{z-t}\,dt,
\qquad T(z)=\frac{z}{z^2-1}-Q_0(z),\qquad z>1.
\]

The even Legendre expansion of \(z/(z^2-x^2)\) has coefficients \((2j+1)Q_j(z)\), so \(T(z)\) is the sum of these coefficients over even \(j\ge2\). In particular,

\[
Q_0(z)=\tfrac12\log\frac{z+1}{z-1},\qquad
Q_2(z)=\frac{(3z^2-1)Q_0(z)-3z}{2}.
\]

For masses squared \(1,M\), put \(a=1+2/M\), \(b=1+2M\). A crossing-symmetric rational amplitude with only these simple channel poles, strict 2SDR behavior, and its scalar residues removed has nonscalar residue coefficients of the form

\[
r_{1,j}=(2j+1)[A Q_j(3)+MC Q_j(b)],
\qquad
r_{M,j}=(2j+1)[C Q_j(a)+D Q_j(3)],
\tag{1}
\]

for even \(j\ge2\). This rational classification follows by writing the denominator as \(D_1D_M\), where \(D_y=(y-s)(y-t)(y-u)\); after removing a constant, the numerator has degree at most two in \(s^2+t^2+u^2,stu\). At each fixed channel pole the residue is a constant plus two simple crossed-channel pole pairs. Scalarlessness fixes the constant to cancel the spin-zero coefficients of the pole terms; it does not affect (1). Equality of the two iterated residues at \((s,t)=(1,M)\) fixes the factor \(M\) in (1). The same formulas and the iterated-residue calculation appear in [two-mass-rational.md](two-mass-rational.md).

Positivity of arbitrarily large even spins implies \(A\ge0\) and \(C\ge0\), since \(3<b\), \(a<3\), and the nearer pole dominates each Legendre tail. Positivity of the heavy spin-two residue further gives

\[
H:=D+C\frac{Q_2(a)}{Q_2(3)}\ge0.
\tag{2}
\]

These necessary inequalities will suffice for extremality. Their sufficiency follows from the next lemma, so the rational scalarless two-mass cone is exactly the simplicial cone \(A,C,H\ge0\).

## Legendre ratio lemma

For integers \(m>n\ge0\), the ratio \(Q_m(z)/Q_n(z)\) strictly decreases on \(z>1\).

To prove this, Rodrigues' formula and integration by parts give

\[
Q_n(z)=2^{-n-1}\int_{-1}^1\frac{(1-t^2)^n}{(z-t)^{n+1}}\,dt>0,
\qquad Q_n(z)\sim c_nz^{-n-1}\quad(z\to\infty),\quad c_n>0.
\]

Let \(U=Q_n,V=Q_m\). Their Legendre differential equations imply

\[
W=(z^2-1)(V'U-U'V),\qquad
W'=[m(m+1)-n(n+1)]UV.
\]

The decay at infinity gives \(W(\infty)=0\); consequently

\[
W(z)=-[m(m+1)-n(n+1)]\int_z^\infty U(t)V(t)\,dt<0.
\]

Thus \((V/U)'<0\), as required. In particular, whenever \(1<a<3\) and \(j>2\),

\[
Q_j(a)-\frac{Q_2(a)}{Q_2(3)}Q_j(3)>0.
\tag{3}
\]

The high-spin dominance used before (2) follows, for example, from the same integral representation by Laplace's method: \(Q_j(z)\) decays exponentially with base \(z+\sqrt{z^2-1}\). No unproved partial-wave positivity claim is used.

## Explicit amplitude

Use the alternate family from [two-mass-rational.md](two-mass-rational.md):

\[
B_M=\frac1{(1-s)(M-t)(M-u)}+\frac1{(M-s)(1-t)(M-u)}+\frac1{(M-s)(M-t)(1-u)}.
\]

Its scalar-subtracted form is

\[
\widehat B_M=B_M-c_1\sum_{v=s,t,u}\frac1{1-v}-c_M\sum_{v=s,t,u}\frac1{M-v},
\]

where

\[
c_1=\frac2{2M+1}\log\frac{M+1}{M},\qquad
c_M=\frac2{M(2M+1)}\log[2(M+1)].
\]

The scalar-subtracted single-mass IST with mass squared \(M\) is

\[
\widehat I_M=\frac1{(M-s)(M-t)(M-u)}-\frac{2\log2}{3M^2}\sum_{v=s,t,u}\frac1{M-v}.
\]

Define

\[
\mathcal F_M=\widehat B_M-\kappa_M\widehat I_M,
\qquad
\kappa_M=\frac{3M}{2M+1}\left(1+\frac{Q_2(a)}{Q_2(3)}\right).
\tag{4}
\]

The minus sign in (4) does not imply a negative spectral measure. Its actual nonscalar residues are

\[
r_{1,j}=(2j+1)MC_MQ_j(b),\qquad
r_{M,j}=(2j+1)C_M\left[Q_j(a)-\frac{Q_2(a)}{Q_2(3)}Q_j(3)\right],
\qquad C_M=\frac4{M(2M+1)}.
\tag{5}
\]

Every light even-spin residue is positive. The heavy spin-two residue vanishes, and every higher even-spin residue is strictly positive by (3). Both residue functions have poles outside \([-1,1]\), yielding exponential spin decay. The amplitude is rational, crossing symmetric, and obeys the strict 2SDR bound; expansion of its partial fractions therefore supplies all equations (F3), with absolute integrability. This is a forward construction, independent of any converse reconstruction theorem.

Set

\[
d_M=M T(b)+M^{-3}\left[T(a)-\frac{Q_2(a)}{Q_2(3)}T(3)\right],
\qquad N_M=C_Md_M>0.
\]

Then \(\mathcal F_M/N_M\) gives a raw feasible coefficient vector, with measures

\[
p_j=\frac{r_{1,j}}{N_M}\delta_1+\frac{r_{M,j}}{M^3N_M}\delta_M.
\tag{6}
\]

Its normalized light spin-two weight is

\[
b_M^{\mathrm{cross}}=\frac{5M Q_2(1+2M)}{M T(1+2M)+M^{-3}\left[T(1+2/M)-Q_2(1+2/M)T(3)/Q_2(3)\right]}.
\tag{7}
\]

At \(M=100\), an exact rational logarithmic enclosure gives

\[
\frac{3113}{10000}<b_{100}^{\mathrm{cross}}<\frac{3114}{10000}<\frac25.
\tag{8}
\]

The approximate value is \(0.31132177694518835949\). The enclosure (8), rather than this decimal, is the certificate used in the hull argument.

## Extremality

Within the three-dimensional scalarless two-mass rational cone, (4) has \(A=H=0\), \(C>0\). Both \(A\) and \(H\) are nonnegative linear functions throughout that cone. Any positive decomposition must therefore have \(A=H=0\) for every summand, forcing every nonzero summand to lie on the same ray. Normalization makes the coefficient vector an extreme point of the two-mass face.

The intended passage to the full moment body uses the finite-mass reconstruction result in [hull-geometry.md](hull-geometry.md). The forward moments define a probability measure on \(t=y^{-2}\in[0,1]\), including any mass at infinity as \(t=0\). Its support being contained in \(\{1,M^{-2}\}\) is the exposed face condition

\[
\int_0^1(t-1)^2(t-M^{-2})^2\,d\nu(t)=0.
\tag{9}
\]

The integrand is nonnegative and strictly positive at \(t=0\), so the face excludes any mass escape. Equation (9) is a continuous affine condition involving only the first five forward moments, hence finitely many coefficient coordinates. Once reconstruction identifies this face with the rational cone above, extremality in the face implies extremality in \(C\).

## Exact arithmetic certificate

Run

```sh
uv run research/scalar-eft-moment-convex-hull/work/finite-mass-endpoint.py
```

The script uses only Python integer and rational arithmetic. For \(x>1\), put \(t=(x-1)/(x+1)\). The finite sum

\[
L_N(x)=2\sum_{k=0}^{N-1}\frac{t^{2k+1}}{2k+1}
\]

satisfies

\[
0<\log x-L_N(x)\le\frac{2t^{2N+1}}{(2N+1)(1-t^2)}.
\]

For \(M=100\), use \(\log101=\log(101/100)+2\log(5/4)+6\log2\), keeping every series rapidly convergent. Forty terms suffice for (8). The certificate was executed successfully on 2026-11-02. It also retains the earlier \(M=2\) endpoint inequality described below.

## Earlier endpoint bound

For \(M=2\), let \(q=Q_2(3)\), \(r=Q_2(2)\), \(h=Q_2(5)\), and \(d=2T(5)+[T(2)-rT(3)/q]/8\). General normalized data (1) have light spin-two weight

\[
\frac{5Aq+10Ch}{A T(3)+Cd+H T(3)/8}.
\]

This is a convex combination of \(5q/T(3)=0.959789451673\ldots\), \(10h/d=0.914543320550\ldots\), and zero. Thus the ssIST at mass one is the unique maximizer within this two-mass cone. The strict inequality between the first two ratios reduces to

\[
\Delta=16qT(5)+qT(2)-[r+16h]T(3)>0.
\]

Writing \(u=\log2,v=\log3\),

\[
\Delta=-96u^2+\frac{753}{8}uv+\frac{79}{2}u-\frac{2361}{32}v+\frac{225}{8}.
\]

The same exact script proves \(2485/10^8<\Delta<2486/10^8\). This endpoint bound does not by itself control the \(\mu\downarrow1\) optimizer limit, since a lower bound equal to the ssIST weight has not been established. The extreme-ray construction avoids that additional requirement.
