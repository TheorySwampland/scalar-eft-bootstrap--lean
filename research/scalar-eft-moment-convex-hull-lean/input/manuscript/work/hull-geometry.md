# Finite-mass face and formal reconstruction

Status: complete structural argument for the counterexample, combined with the explicit feasible extreme ray and numerical constant certified in the finite-mass endpoint calculation. The construction uses only the elementary gap-two witness lower bound from the positive-witness route. This result awaits independent review.

## Scope

The [entry](../ENTRY.md) and [exact formulation](../input/scalar-eft-convex-hull-refinement-2026-10-22.md) were read in full. This route concerns exhaustion, not the separate claim of positive threshold weight. All amplitudes below are initially formal crossing-symmetric series. Analytic reconstruction is derived only in the special case of finitely many spectral masses.

## Formal reconstruction at finitely many masses

Suppose a raw feasible measure is supported at the distinct masses squared \(a_1,\ldots,a_N\). Put \(p_{ij}=p_j(\{a_i\})\), and define the formal series

\[
H_i(u)=\sum_{n\ge0}\left(\sum_jp_{ij}v_{j,n}\right)(u/a_i)^n.
\]

Every coefficient is finite: absolute integrability in (F3), or the baseline bounds on \(X=j(j+1)/y\), gives every spin moment at a fixed mass. Let \(A(s,u)\) be the full formal series prescribed by \(g\), with arbitrary constant term and \(t=-s-u\). The kernel (F2) says exactly that

\[
A(s,u)-\sum_i a_i^3 H_i(u)
\left[\frac1{a_i-s}+\frac1{a_i+s+u}\right]
\]

has degree at most one in \(s\), as a formal series over \(\mathbb R[[u]]\). Indeed, for \(s^{k-q}u^q\), the first fraction contributes \(v_{j,q}\), and the second contributes

\[
\sum_{n=0}^q(-1)^{k-n}\binom{k-n}{q-n}v_{j,n},
\]

both multiplied by \(a_i^{2-k}p_{ij}\). Their sum is precisely \(w_{j;kq}\).

Set \(D(z)=\prod_i(a_i-z)\). Multiplication by \(D(s)D(t)\) shows that \(D(s)D(t)A\) has degree at most \(2N+1\) in \(s\). Consequently

\[
B(s,u)=D(s)D(t)D(u)A(s,u)
\]

has the same bound. Crossing gives the same finite bound in \(u\), so \(B\) is a polynomial, not merely a formal series. It is symmetric in \(s,t,u\), and hence is a polynomial in

\[
\sigma_2=s^2+t^2+u^2,\qquad \sigma_3=stu.
\]

Its total degree in the two invariant variables is at most \(N\). To see this, the coefficient of \(s^{2d}\) in its invariant-degree-\(d\) part is a linear combination of the distinct monomials \(2^m(-u)^n\), with \(m+n=d\). It cannot vanish identically unless that whole part vanishes. Thus \(2d\le2N+1\), which gives \(d\le N\).

Therefore every raw feasible finite-mass sequence has the rational reconstruction

\[
A(s,t,u)=\frac{P(\sigma_2,\sigma_3)}{D(s)D(t)D(u)},
\qquad \deg P\le N
\]

up to the freely chosen constant already included in \(P\). No general analytic-amplitude equivalence has been assumed.

Taking its residue at \(s=a_i\) identifies \(a_i^3H_i(u)\) with a rational function of \(u\). This also makes the original spin measure determinate. Its Taylor coefficients about \(u=0\) are nonnegative; rationality gives a positive convergence radius. For sufficiently small \(u>0\), Tonelli therefore gives

\[
\sum_jp_{ij}P_j(1+2u/a_i)=H_i(u)<\infty.
\]

The exponential growth of \(P_j(z)\) for fixed \(z>1\) gives an exponential spin tail. The Legendre expansion converges analytically on an ellipse containing the physical interval and is uniquely the rational residue above. This justifies extracting individual \(p_{ij}\) from that residue.

## Consequence for two masses

For masses \(1,M\), \(M>1\), the numerator has invariant degree at most two. At either pole it is a polynomial of degree at most two in the angular variable \(z^2\), divided by a product of two distinct linear factors in \(z^2\). Partial fractions leave a constant and two simple rational terms. Scalarlessness fixes the constant to cancel the spin-zero coefficients of the two rational terms; the constant itself need not vanish. It does not affect any nonzero-spin coefficient.

Writing \(Q_j\) for the Legendre function of the second kind and \(r_{ij}=a_i^3p_{ij}\), the nonzero-spin residues therefore have the form

\[
r_{1j}=(2j+1)\left[AQ_j(3)+BQ_j(2M+1)\right],
\]

\[
r_{Mj}=(2j+1)\left[CQ_j(1+2/M)+DQ_j(3)\right].
\]

Crossing of the double residue at \((s,t)=(1,M)\) gives \(B=MC\). Positivity at large even spin gives \(A\ge0\) and \(C\ge0\), because the smaller argument in each expression has the slower decaying \(Q_j\) tail. This last fact needs no delicate asymptotic formula: Rodrigues' formula and integration by parts give

\[
Q_j(z)=\frac1{2^{j+1}}\int_{-1}^1\frac{(1-t^2)^j}{(z-t)^{j+1}}\,dt>0,
\]

and therefore for \(1<z_1<z_2\),

\[
\frac{Q_j(z_2)}{Q_j(z_1)}\le
\left(\frac{z_1+1}{z_2+1}\right)^{j+1}\longrightarrow0.
\]

See [the explicit two-mass calculation](two-mass-rational.md) for the double-residue normalization.

In particular, a nonzero spectrum confined to these masses cannot have only spin two at its lower mass. A linear combination of the two distinct \(Q_j\) tails cannot vanish at every even \(j\ge4\) without both coefficients vanishing. If the lower mass has any weight, it has arbitrarily high even spins.

For a single spectral mass, the same reasoning leaves only one nonconstant rational angular profile. Scalarlessness and normalization identify the unique point with the normalized scalar-subtracted IST at that mass.

## Closure on a finite-mass face

The even forward coefficients define a unique Hausdorff probability marginal on \(x=y^{-2}\in[0,1]\):

\[
m_\ell(g)=\frac12a_{2\ell+2,0}(g),\qquad \ell\ge0.
\]

For raw measures these are \(\mathbb E[x^\ell]\), with \(m_0=1\). The assertion extends to \(C\) by coefficientwise closure and compactness of probability measures on \([0,1]\).

If this marginal has no atom at \(x=0\), a coefficient limit admits a raw spectral representation. For an approximating sequence, absence of an atom at zero makes the mass variables tight. The baseline uniform moments of \(X=j(j+1)/y\), together with mass tightness, make the spin variables tight as well. Extract a weak limit on the discrete-spin/finite-mass space. For each fixed kernel,

\[
\left|y^{2-k}w_{j;kq}\right|\le c_{kq}(1+X^q),
\]

and a higher uniform moment gives uniform integrability. Thus every equation and absolute-integrability requirement in (F3) passes to the limit. In particular, if the marginal is supported on finitely many nonzero \(x\)'s, the raw limit has exactly the corresponding allowed finite mass support. No mass or angular contribution can escape in this face.

Define the finite-coordinate functional

\[
\mathcal L_M(g)=\int (x-1)^2(x-M^{-2})^2\,d\nu_g(x).
\]

It uses only \(a_{20},a_{40},a_{60},a_{80},a_{10,0}\), is nonnegative on \(C\), and vanishes exactly on the exposed face \(F_{1,M}\) whose raw spectral masses are confined to \(\{1,M\}\). Its integrand is strictly positive at zero, so this face contains no escape mass.

## Reduction of exhaustion to generator clusters

Let

\[
U=\{S_\lambda e:\lambda\ge1,\ \mu>1,\ e\in E_\mu\},\qquad T=\overline U\subset C.
\]

The compactness of \(C\) makes \(T\) compact. The closed convex hull of \(U\) consists of barycenters of probability measures on \(T\). This follows by taking weak limits of the finite discrete probability measures representing finite convex combinations; each coordinate is bounded and continuous on \(T\).

If a barycenter lies in \(F_{1,M}\), nonnegativity of \(\mathcal L_M\) forces its representing probability measure to be supported on \(T\cap F_{1,M}\). Thus exhaustion would imply

\[
F_{1,M}=\overline{\operatorname{conv}}(T\cap F_{1,M}).
\]

This statement does not interchange a derivative cutoff, a spin cutoff, or optimization with projection. It concerns the fixed compact body and one exact continuous functional.

## Extreme two-mass point

Use \(M=100\), and abbreviate \(a=1+2/M\), \(b=1+2M\), and \(q=Q_2(a)/Q_2(3)\). The [finite-mass endpoint calculation](finite-mass-endpoint.md) constructs the scalarless two-mass ray

\[
A=0,\qquad C=1,\qquad B=M,\qquad D=-q.
\]

Its residue coefficients are

\[
r_{1j}=(2j+1)M Q_j(b),\qquad
r_{Mj}=(2j+1)\left[Q_j(a)-qQ_j(3)\right].
\]

They are positive at every even \(j\ge2\) at the lower mass; the heavy spin-two coefficient vanishes, and every heavier even-spin coefficient is positive. The required comparison of \(Q_j\) follows directly from the Legendre differential equation: for \(j>2\),

\[
\frac{d}{dz}\frac{Q_j(z)}{Q_2(z)}<0\qquad(z>1).
\]

Indeed, for \(W=Q_j'Q_2-Q_jQ_2'\),

\[
\bigl[(z^2-1)W\bigr]'=[j(j+1)-6]Q_jQ_2>0.
\]

Its boundary value at infinity is zero, so \(W<0\). Since \(a<3\), this proves \(Q_j(a)>qQ_j(3)\). Exponential decay gives all spin moments and absolute integrability. The exact rational amplitude realizing this ray, including its scalar subtraction, is provided in the endpoint calculation.

Normalize by

\[
\mathcal N=M T(b)+M^{-3}\left[T(a)-qT(3)\right],
\qquad
T(z)=\frac{z}{z^2-1}-Q_0(z).
\]

The resulting point \(h\in C_0\cap F_{1,M}\) has

\[
p_2(\{1\})=\frac{5M Q_2(b)}{\mathcal N}<\frac25.
\]

The exact-log evaluation at \(M=100\) is approximately \(0.31132178\), with the strict rational comparison certified in the endpoint calculation. No optimizer estimate is used here.

This point is extreme in \(C\). First consider a convex decomposition inside \(F_{1,M}\). The finite-mass reconstruction parameterizes every constituent by \((A,C,D)\). The two linear nonnegative quantities \(A\) and the heavy spin-two residue vanish at \(h\), so they vanish in every constituent. Thus every constituent has \(A=0\) and \(D=-Cq\), and normalization fixes \(C\). There is no residual contact freedom because all points in this face have unit probability at the two finite masses; the full moment sequence and the normalization determine their coefficients. Every constituent is therefore \(h\). Finally, because \(F_{1,M}\) is an exposed face, every convex decomposition of \(h\) in \(C\) already lies in that face. Hence \(h\) is extreme in \(C\).

## Exclusion from the generator closure

Only one threshold lower bound is needed:

\[
\beta_2\ge \frac1{6\zeta(3)-5}>\frac25.
\]

It is supplied by the \(\ell=1\) member of [the positive-witness construction](positive-witness.md). At that member the second mass is two. Its isolated spin-two residue is \(1/3\); its pre-subtraction normalization is \(2\zeta(3)\), and subtracting just the known light scalar already removes \(5/3\). Removing the remaining scalar measure can only increase the normalized spin-two weight. The elementary bound \(\zeta(3)<5/4\) gives the displayed strict inequality. Monotonicity then implies \(\beta_\mu>2/5\) whenever \(1<\mu\le2\).

Suppose, for contradiction, that a sequence of scaled limiting maximizers converges to \(h\):

\[
S_{\lambda_n}e_n\longrightarrow h,\qquad e_n\in E_{\mu_n}.
\]

By the definition of the augmented closure, choose a diagonal sequence of raw near-maximizers approximating all these coefficient vectors, with marked weights \(b_n-\beta_{\mu_n}\to0\). After scaling, their marked atom is at \((j,y)=(2,\lambda_n)\), and the rest has \(y\ge\lambda_n\mu_n\). Their coefficient sequence still converges to \(h\). The no-escape argument above gives tight spectral measures and a raw subsequential limit representing \(h\).

Since \(h\) has positive mass at \(y=1\) and every approximating measure has \(y\ge\lambda_n\ge1\), necessarily \(\lambda_n\to1\). Pass to a subsequence on which \(\mu_n\) has a limit in the compactified interval \([1,\infty]\).

* If \(\mu_n\to\mu_*>1\) is finite, the only possible lower-mass contribution in the limit is the marked spin-two atom. This contradicts the strictly positive spin-four weight of \(h\) at mass one.
* If \(\mu_n\to\infty\), no escape mass forces the remainder mass to vanish. The limit is the pure spin-two atom at one, again contradicting \(h\) (and also the degree-four null equation).
* If \(\mu_n\to1\), then eventually \(\mu_n\le2\), so \(b_n\ge2/5+o(1)\). The marked atom survives weak convergence at \((2,1)\), giving \(p_2(\{1\})\ge2/5\) in the limiting raw measure. The finite-mass reconstruction makes that measure unique, whereas \(h\) has \(p_2(\{1\})<2/5\). This is a contradiction.

All cases are excluded, so \(h\notin T=\overline U\).

## Failure of exhaustion

If the extreme point \(h\) belonged to \(\overline{\operatorname{conv}}U\), compactness would represent it as the barycenter of a probability measure on \(T\). Extremeness in \(C\) forces that probability measure to be supported on the singleton \(\{h\}\), so \(h\in T\). This contradicts the previous section. Hence

\[
\boxed{h\in C_0\subset C,\qquad h\notin\overline{\operatorname{conv}}U.}
\]

Thus the exhaustion equality is false. The argument does not require the all-threshold positivity theorem, even though that separate theorem is obtained by the positive-witness route. It also does not rely on numerical optimization, uniqueness of threshold maximizers, or an amplitude-reconstruction theorem outside the finite-mass face.

## Abandoned endpoint route

An earlier attempted shortcut would have shown that every generator cluster in \(F_{1,2}\) is a single-mass ssIST point, assuming \(\liminf_{\mu\downarrow1}\beta_\mu\) equals the ssIST spin-two fraction \(0.95978945\ldots\). That endpoint lower bound was not established: in explicit families, several spin-two states coalesce as the gap tends to one, so the limiting total spin-two weight need not equal the marked weight. The extreme-point construction above avoids this issue and uses only the gap-two witness bound \(\beta_2>2/5\).
