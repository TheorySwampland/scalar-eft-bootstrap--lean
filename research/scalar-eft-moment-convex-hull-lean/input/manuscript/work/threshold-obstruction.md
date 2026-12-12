# Large-threshold limit

Status: complete endpoint derivation from (F1)–(F7), pending independent review. Combined with the positive family, the final section proves `beta_mu >= 1/4` at every finite threshold, `beta_mu -> 1/4`, and convergence of every limiting-maximizer choice to the normalized pure-spin-two coefficient vector. This does not settle the hull equality. The existing baseline uniform bounds on all moments of `X = j(j+1)/y` are used without re-proving them.

## Result

Let `mu_n -> infinity` and let `(g_n,b_n)` belong to `G_{mu_n}`, with `b_n -> b`. Define the unit-mass pure spin-two exchange expression

\[
 A_2(s,t,u)=\frac12\sum_{\mathrm{cyc}}\frac{P_2(1+2t)+P_2(1+2u)}{1-s},\qquad s+t+u=0.
\]

Its quadratic coefficient is `g_2(A_2)=4`. Write `h` for the normalized contact vector and `a` for the coefficient vector of `A_2/4`, omitting the constant as in the problem. Then necessarily

\[
 0\le b\le\frac14,\qquad g_n\longrightarrow (1-4b)h+4b a
 \quad\text{coefficientwise}.
\tag{T1}
\]

The assertion concerns the limit of feasible sequences. It does not insert the raw spin-two atom into the feasible set, and it does not prove `a` belongs to `C`.

Consequently, monotonicity gives a well-defined number

\[
 \beta_\infty=\lim_{\mu\to\infty}\beta_\mu\in[0,1/4].
\]

For every choice `e_mu in E_mu`, the coefficients approach the same vector `(1-4 beta_infinity)h+4 beta_infinity a` as `mu -> infinity`. The often anticipated pure-spin-two endpoint is therefore equivalent to the additional numerical value `beta_infinity=1/4`; it is not implied by compactness alone.

## Null polynomial

Set `L=j(j+1)` and `X=L/y`. For `r>=3` use

\[
 F_r(L)=w_{j;r+2,r}-w_{j;r+2,2}.
\]

Its leading term is `2 L^r/(r!)^2`. Moreover,

\[
 F_r(6)=-6\qquad(r\ge3).
\tag{T2}
\]

To see this directly, at spin two only `v_0=1`, `v_1=6`, `v_2=6` are nonzero. Substitution in (F2) yields

\[
 w_{2;r+2,r}=(-1)^r\frac{r^2-9r+2}{2},\qquad
 w_{2;r+2,2}=(-1)^r\frac{r^2-9r+2}{2}+6.
\]

At degree four use instead

\[
 F_2(L)=w_{j;4,2}-3w_{j;4,0}=\tfrac12L^2-4L,
\]

which likewise has `F_2(6)=-6` and leading term `2 L^2/(2!)^2`.

For each `n`, write the raw measure as `p_n=b_n delta_(2,1)+r_n`. Crossing gives

\[
 \int y^{-r}F_r(L)\,dr_n=6b_n\qquad(r\ge2).
\tag{T3}
\]

Every lower-degree monomial in `F_r` contributes at most

\[
 \left|\int y^{-r}L^a\,dr_n\right|
 \le\mu_n^{a-r}\int X^a\,dr_n\longrightarrow0
 \qquad(0\le a<r),
\]

using the baseline uniform moment bounds. Thus the pushforward measures `nu_n=(X)_*r_n` satisfy

\[
 \int x^r\,d\nu_n(x)\longrightarrow3b(r!)^2\qquad(r\ge2).
\tag{T4}
\]

Their masses are `1-b_n`. Tightness follows from the second-moment bound, and the bounds on one higher moment imply uniform integrability of every fixed power. Every weak limit `nu` therefore has total mass `1-b` and the moments in (T4).

## Determinate escape law

Let `Q` be the probability law of the product of two independent exponential random variables of mean one. A direct density formula and its moments are

\[
 q(x)=\int_0^\infty e^{-t-x/t}\frac{dt}{t}\quad(x>0),\qquad
 \int_0^\infty x^r q(x)\,dx=(r!)^2.
\tag{T5}
\]

The density is also `2 K_0(2 sqrt(x))`, but no Bessel identity is needed: Tonelli's theorem and the gamma integral prove (T5).

Although (T4) starts at the second moment, it uniquely determines `nu` away from zero. Define the finite measure `theta(dx)=x^2 nu(dx)`. Its moments are `3b((r+2)!)^2`. The reference measure `3b x^2 Q(dx)` has the same moments. Here is a direct determinacy argument that avoids assuming a reconstruction theorem for amplitudes.

Push either measure forward by `x -> sqrt(x)` and symmetrize on the real line. The even moments agree, and the odd moments vanish. For every real `0<c<2`, monotone convergence gives

\[
 \int\cosh(c\sqrt{x})\,d\theta(x)
 =3b\sum_{r=0}^\infty\frac{c^{2r}((r+2)!)^2}{(2r)!}<\infty.
\]

The ratio test proves convergence because the ratio approaches `c^2/4<1`. Thus both symmetric measures have an exponential moment, their moment-generating functions are analytic near zero and have identical Taylor coefficients, and uniqueness of Fourier transforms identifies them. It follows that

\[
 x^2\nu(dx)=3b x^2Q(dx).
\]

Consequently

\[
 \nu=3bQ+(1-4b)\delta_0.
\tag{T6}
\]

Positivity gives `b<=1/4`, and in particular the first moment is forced to be `int x dnu = 3b`. This proof also handles `b=0`: the second moment then vanishes, so the whole measure is concentrated at zero.

Because every subsequential limit is the measure in (T6), the entire sequence `nu_n` converges to it. The total original probability includes the distinguished atom of mass `b`, so its compactified `X` law additionally has `b delta_6`; (T6) describes only the high-mass remainder.

## Coefficient identification

For fixed `k>=3`, the polynomial kernel has degree at most `q<=k-2`. If `q<k-2`, the high-mass remainder contribution vanishes by the same moment estimate used above. At `q=k-2`, its limit is

\[
 \frac{2}{((k-2)!)^2}\int x^{k-2}\,d\nu(x)=6b.
\tag{T7}
\]

For `k=3`, this uses the first moment determined in (T6); for all higher degrees it is immediate from (T4). Thus

\[
 a_{kq}(g_n)\longrightarrow
 b w_{2;kq}+6b\,\mathbf1_{q=k-2}\qquad(k\ge3,\ 0\le q\le k-2).
\tag{T8}
\]

These are exactly the coefficients of `b A_2`. One direct check uses the standard twice-subtracted fixed-`u` representation: the spin-two exchange has the same two channel residues as the spin-two dispersive kernel, while the remaining crossed-channel term contributes `6s^2/(1-u)` to the coefficients with `s` degree at least two; the discrepancy at every degree is therefore `6 delta_(q,k-2)`. Equivalently, substituting `P_2(1+2z)=1+6z+6z^2` in the explicit rational expression verifies the identity by geometric-series expansion.

At degree two, every feasible vector has `a_20=2`, whereas `a_20(b A_2)=8b`. Adding `(1-4b)(s^2+t^2+u^2)` restores the prescribed normalization. Coefficient completeness from the baseline then proves (T1).

For the assertion about `E_mu`, given any sequence `mu_n -> infinity` and `e_n in E_{mu_n}`, choose raw `(g_n,b_n) in G_{mu_n}` approximating `e_n` on the first `n` coordinates and with `|b_n-beta_{mu_n}|<1/n`. This is allowed by the augmented closure defining `E_mu`. Apply (T1) and let `n` grow.

## Implication before the positive construction

This route finds no finite-threshold obstruction. It explains how a fixed spin-two threshold weight can coexist with arbitrarily high remaining masses: the remainder spins must scale with the square root of mass squared, and their `X` distribution must retain the nontrivial product-exponential law. Sending all other masses high while holding spins fixed loses precisely this escape contribution and cannot work.

The endpoint description alone does not establish that the compactified law is approximable by feasible measures for any finite threshold. A construction must satisfy all null equations at each finite threshold and preserve positivity, not merely match the limiting moments. The final section below closes this existence gap using the positive family. Exhaustion is separately refuted in [hull-geometry.md](hull-geometry.md).

## Failed finite rational ansatz

An exploratory counting argument warns against a simple finite-mass rational construction. Suppose a crossing-symmetric rational expression has common denominator `prod_i (a_i-s)(a_i-t)(a_i-u)` for `N` distinct mass levels and a polynomial numerator in the elementary crossing invariants. At `s=1`, a pure spin-two residue requires the numerator, as a polynomial in `v=tu`, to contain the degree-`N` crossed denominator times a degree-one spin-two polynomial. This demands degree at least `N+1` in `v`. But the strict fixed-transfer bound requires cancellation of all numerator invariant-degree terms above `N`, since the denominator grows like `s^(2N)`. The standard finite polynomial ansatz therefore cannot simultaneously have that residue and the strict bound.

This counting argument alone is an ansatz obstruction. The separate formal reconstruction argument subsequently obtained in [hull-geometry.md](hull-geometry.md) supplies the finite-mass rationality result directly from (F1)–(F3).

## Saturation from the positive family

The construction in [positive-witness.md](positive-witness.md) strengthens the endpoint result above to

\[
 \boxed{\beta_\mu\ge\frac14\ (\mu>1),\qquad
 \lim_{\mu\to\infty}\beta_\mu=\frac14,\qquad
 \lim_{\mu\to\infty}e_\mu=a\ \text{for every }e_\mu\in E_\mu.}
\tag{T9}
\]

In particular, the normalized pure-spin-two coefficient vector `a` belongs to `C`, and it lies in the outer closure of the proposed generating family. This does not make the single raw spin-two atom feasible. The high-mass remainder is essential, with the escape law in (T6) at `b=1/4`.

Here is the complete limiting calculation. Use the positive family's parameter `ell>0`, and abbreviate

\[
 a_\ell=\frac{1+\ell}{2},\qquad d_\ell=\frac{1+3\ell}{2}.
\]

Its unnormalized total dispersive mass is

\[
 M_\ell(0,0)=2\sum_{N=0}^\infty
 \frac{\ell}{N+\ell}
 \left[\frac{(a_\ell)_N}{(d_\ell)_N}\right]^2.
\tag{T10}
\]

Uniform gamma-ratio asymptotics for `0<ell<=ell_0`, with any fixed sufficiently small `ell_0`, give for `N>=1`

\[
 \left[\frac{(a_\ell)_N}{(d_\ell)_N}\right]^2
 =c_\ell N^{-2\ell}\bigl(1+O(N^{-1})\bigr),\qquad
 c_\ell=\left[\frac{\Gamma(d_\ell)}{\Gamma(a_\ell)}\right]^2\longrightarrow1.
\]

The error constant is uniform because both gamma parameters stay in a compact positive interval. Also `ell/(N+ell)=ell/N+O(ell^2/N^2)`. Therefore

\[
 M_\ell(0,0)=2+2\ell c_\ell\sum_{N=1}^\infty N^{-1-2\ell}+O(\ell)
 \longrightarrow3.
\tag{T11}
\]

The last limit follows directly from the integral comparison

\[
 \frac1{2\ell}\le\sum_{N=1}^\infty N^{-1-2\ell}
 \le1+\frac1{2\ell}.
\]

The scalar residue at the lightest mass is exactly `5/3`. The normalization `Z_ell` after removing all scalars consequently obeys

\[
 Z_\ell\le M_\ell(0,0)-\frac53,
 \qquad
 b_\ell=\frac1{3Z_\ell}
 \ge\frac1{3M_\ell(0,0)-5}.
\tag{T12}
\]

Since (T11) sends the denominator to four, `liminf b_ell>=1/4`. The family is feasible in `G_{1+1/ell}`. Applying (T1) to every convergent subsequence of its weights gives `limsup b_ell<=1/4`. Thus `b_ell->1/4`, and (T1) also gives its coefficientwise convergence to `a`.

For any fixed finite `mu`, all sufficiently small positive `ell` satisfy `1+1/ell>=mu`, so these same measures belong to `G_mu`. Taking the supremum gives `beta_mu>=1/4`. The endpoint upper bound already proved gives `beta_infinity<=1/4`, which establishes (T9). No interchange of an optimization with a truncation is used.
