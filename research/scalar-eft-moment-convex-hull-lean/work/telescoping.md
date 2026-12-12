# Crossing by a telescoping rectangle

This is an alternative derivation of the all-order crossing identity in [the threshold construction](../input/manuscript/work/positive-witness.md), equation (1). It uses the same residues as [the finite interpolation route](string.md). The proof below is a mathematical derivation. See [STATE.md](STATE.md) for the status of the Lean implementation. It does not address partial-wave positivity or the closed hull.

## Identity

Take real $a,b,c>0$ and put $2h=1+a+b+c$. Write $(x)_n=\prod_{i<n}(x+i)$ and

$$
R_n^b=\frac{(h-b)_n^2}{(h)_n^2},\qquad
S_h(a,b,c)=\sum_{n\ge0}R_n^b
\left(\frac1{a+n}+\frac1{c+n}\right).
$$

Then $S_h(a,b,c)=S_h(a,c,b)$. The summand already has symmetry under $a\leftrightarrow c$, so the series is symmetric in all three arguments.

For integers $n,k\ge0$ introduce
$$
\begin{aligned}
D_{nk}&=\frac{(h-b)_n^2(h-c)_k^2}{(h)_{n+k}^2},\\
U_{nk}&=D_{nk}\left(\frac1{a+n+k}+\frac1{c+n}\right),\\
V_{nk}&=D_{nk}\left(\frac1{a+n+k}+\frac1{b+k}\right).
\end{aligned}
$$

The local identity is
$$
U_{nk}-U_{n,k+1}=V_{nk}-V_{n+1,k}. \tag{T1}
$$

Indeed write $H=h+n+k$, $X=b+k$, $Y=c+n$, and $A=a+n+k+1=2H-X-Y$. We have $H^2D_{n,k+1}=(H-Y)^2D_{nk}$ and $H^2D_{n+1,k}=(H-X)^2D_{nk}$. Thus

$$
\begin{aligned}
H^2(U_{n,k+1}-V_{n+1,k})
&=D_{nk}\left(
  \frac{(H-Y)^2-(H-X)^2}{A}
  +\frac{(H-Y)^2}{Y}-\frac{(H-X)^2}{X}\right)\\
&=D_{nk}\left((X-Y)+H^2(1/Y-1/X)+Y-X\right)\\
&=H^2(U_{nk}-V_{nk}).
\end{aligned}
$$

No division by either rising factorial in the numerator is used. In particular the identity holds if either sequence terminates. Summing (T1) on a finite rectangle gives

$$
\sum_{n<N} U_{n,0}-\sum_{k<K} V_{0,k}
=\sum_{n<N} U_{n,K}-\sum_{k<K} V_{N,k}. \tag{T2}
$$

The two left edges are the partial sums for the desired permutation. An equivalent single-step formula follows from $K=1$ and $N\to\infty$,

$$
S_h(a,b,c)=\frac1a+\frac1b+
\left(\frac{h-c}{h}\right)^2 S_{h+1}(a+1,b+1,c). \tag{T3}
$$

## Convergence for positive arguments

For $x=b,c$ write $r_n^x=(h-x)_n^2/(h)_n^2$. Since $0<x<2h$,

$$
r_n^x-r_{n+1}^x
=\frac{x r_n^x}{h+n}\left(2-\frac{x}{h+n}\right)
\ge x\left(2-\frac{x}{h}\right)\frac{r_n^x}{h+n}\ge0 .
$$

Consequently $\sum_n r_n^x/(h+n)<\infty$ and $r_n^x\to0$ by monotonicity and harmonic divergence. The same summability holds with $h+n$ replaced by $q+n$ for any $q>0$. From $(h)_{n+k}=(h)_n(h+n)_k\ge(h)_n(h)_k$ we obtain $0\le D_{nk}\le r_n^b r_k^c$. Thus

$$
0\le\sum_{n<N} U_{n,K}\le r_K^c S_h(a,b,c),\qquad
0\le\sum_{k<K} V_{N,k}\le r_N^b S_h(a,c,b).
$$

Both bounds vanish as $N=K\to\infty$. This gives the real identity, with absolute convergence.

## Coefficientwise version for the EFT spectrum

Let $\ell>0$, $a=\ell(1-s)$, $b=\ell(1-u)$, $c=\ell(1+s+u)$ and $h=(1+3\ell)/2$. Then $\ell S_h(a,b,c)$ is exactly the series in the [positive witness](../input/manuscript/work/positive-witness.md). All factors inverted in (T1) have nonzero constant term, so the finite identities hold in formal series in $s,u$.

For a series $P$ write $\|P\|_\rho=\sum_{r,q\ge0}|[s^r u^q]P|\rho^{r+q}$ at $\rho=1/4$. It suffices to use the triangle inequality and $\|PQ\|_\rho\le\|P\|_\rho\|Q\|_\rho$, both following from the nonnegative Cauchy product bound. Alternatively use the sums restricted to $r+q\le d$ for each fixed $d$. The same inequalities hold for these finite sums, and all estimates below are uniform in $d$.

Put $r_n=(h-\ell/2)_n^2/(h)_n^2$, so $r_n\to0$ and $L=\sum_{n\ge0}r_n/(\ell+n)<\infty$ by the preceding difference estimate with $x=\ell/2$. Each of $\|h-b+i\|_\rho$ and $\|h-c+i\|_\rho$ is at most $h-\ell/2+i$. The same holds after any permutation of $a,b,c$. Hence $\|D_{nk}\|_\rho\le r_n r_k$. The geometric series for each propagator gives, for $v=a,b,c$ and $j\ge0$,

$$
\left\|\frac1{v+j}\right\|_\rho\le\frac1{\ell/2+j}\le\frac2{\ell+j}.
$$

In particular the two left edges of (T2) converge absolutely at every order. For any fixed monomial, the right side obeys

$$
\left|[s^r u^q]\left(\sum_{n<N} U_{n,K}-\sum_{k<K} V_{N,k}\right)\right|
\le 4^{r+q+1}L(r_K+r_N)\longrightarrow0 .
$$

This proves the full formal crossing identity without interchanging an unbounded derivative order with a limit. It also checks (T3) for fixed coefficients, with $h,\ell$ treated as parameters.

## Bridge to the invariant ring

For each $n$ let $P_n(v)=(h-v)_n^2/(h)_n^2$ as a one-variable polynomial. The cyclic average of the three possible choices of $b$ in the partial sum has at each level the term

$$
\frac13\left(
 \left(\sum_v P_n(v)\right)\left(\sum_v \frac1{v+n}\right)
 -\sum_v\frac{P_n(v)}{v+n}
\right),
$$

where $v$ runs over the three positions $a,b,c$. By (T2) and the uniform coefficient estimates this average has the same coefficientwise limit as the original series. This is an exact way to maintain crossing at finite stages.

Write $p=a+b+c=3\ell$, $X=ab+bc+ca$, $Y=abc$. Every $v$ satisfies $v^3=pv^2-Xv+Y$, so the power sums $A_j=\sum_v v^j$ lie in the invariant ring by induction from $3,p,p^2-2X$. For $D_j=\sum_v v^j/(v+n)$ one has

$$
D_0=\frac{X+2np+3n^2}{Y+nX+n^2p+n^3},\qquad D_{j+1}=A_j-nD_j.
$$

The denominator of $D_0$ has constant coefficient $(\ell+n)^3>0$. The averaged term therefore uses only addition, multiplication, negation and regular inversion starting with constants and

$$
X=\ell^2(3-\sigma_2/2),\qquad Y=\ell^3(1-\sigma_2/2-\sigma_3),
$$

where $\sigma_2=s^2+t^2+u^2,\ \sigma_3=stu,\ t=-s-u$. These are precisely the operations of [SymSeries](../output/ScalarHull/Series.lean). At every degree the space spanned by the F1 monomials is finite dimensional and closed. Passing to the coefficientwise limit therefore preserves membership, which is the crossing input needed by the remainder of the positive-witness argument.

## A finite-gap bound by telescoping shifted levels

The stronger estimate in [StringWeightAll.lean](../output/ScalarHull/StringWeightAll.lean) applies to all $\ell>0$. Its implication for $\beta_\mu$ uses the partial-wave positivity and normalization in [the witness construction](../input/manuscript/work/positive-witness.md). This calculation is separate from (T1)–(T3).

Set $q_j=(h-\ell)_j^2/(h)_j^2=R_j(0)$ and let $w_j=2\ell q_j/(\ell+j)$ denote the total forward weight at level $j$ before scalar removal. Then
$$
q_j-q_{j+1}-w_{j+1}
=\frac{\ell q_j\left(j+1/2+2(j+1)\ell+3\ell^2/2\right)}
{(j+h)^2(\ell+j+1)}>0.
$$
Using the first two weights exactly and telescoping the rest gives
$$
 M_\ell(0,0)<w_0+w_1+q_1
 =3-\frac{2\ell}{1+3\ell}.
$$
Removing the first scalar alone decreases the normalization by $5/3$ while retaining a spin-two contribution of $1/3$. Thus
$$
b_\ell\ge\frac{1}{3M_\ell(0,0)-5}>\frac{1+3\ell}{4+6\ell}>\frac14.
$$
Choosing $\ell=1/(\mu-1)$ gives a strict bound at every finite $\mu>1$ compatible with the limiting value $1/4$.
