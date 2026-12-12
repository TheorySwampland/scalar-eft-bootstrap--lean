# Positive threshold witness by finite interpolation and a Gram recurrence

This note addresses the two external mathematical steps in the [positive witness](../input/manuscript/work/positive-witness.md), equations (1) and (2). It supplies direct proofs for every real $\ell>0$. The chosen spectrum and residues are those of [Cheung, Hillman and Remmen](https://arxiv.org/abs/2408.03362v2), with the massless term removed. The proof of positivity below concerns the special four-dimensional parameter line in the manuscript. [Mansfield and Spradlin](https://arxiv.org/abs/2409.09561v2) consider a larger class. For the status of the Lean implementation see [STATE.md](STATE.md).

## Target

Write $t=-s-u$, $y_j=1+j/\ell$ and $(x)_j=\prod_{i=0}^{j-1}(x+i)$. Set

$$
 R_j(u)=\left(\frac{((1+\ell)/2+\ell u)_j}{((1+3\ell)/2)_j}\right)^2,
 \qquad
 M(s,u)=\sum_{j=0}^{\infty}R_j(u)
 \left(\frac{1}{y_j-s}+\frac{1}{y_j-t}\right).
$$

Here $j$ indexes a mass level. The partial-wave spin will be called $d$. We want the following facts.

* At each total order, all coefficients of the displayed series converge absolutely and its homogeneous part is a polynomial in $\sigma_2=s^2+t^2+u^2$ and $\sigma_3=stu$.
* In $z=1+2u/y_j$, the polynomial $R_j(u)$ has a nonnegative Legendre expansion supported on even degrees.

## Finite interpolation

Use $p=3\ell$, $h=(p+1)/2$ and $a=\ell(1-s)$, $b=\ell(1-u)$, $c=\ell(1-t)$. Thus $a+b+c=p$, $R_j(u)=((h-b)_j/(h)_j)^2$, and the propagator pair becomes $\ell((a+j)^{-1}+(c+j)^{-1})$.

Fix $K\geq 1$. For $0\leq j<K$ put

$$
 Z_{Kj}=K^2(p+K-1)_j\frac{(K-1)!}{(K-1-j)!},
 \qquad
 E_{Kj}(u)=\frac{Z_{Kj}}{(b+K-1-j)_{j+1}(p+K-1-b)_{j+1}}.
$$

We claim that

$$
 S_K=\sum_{j=0}^{K-1}R_j(u) E_{Kj}(u)\left(\frac{1}{a+j}+\frac{1}{c+j}\right)
 =\frac{B_K(X,Y)}{(a)_K(b)_K(c)_K},
 \quad X=ab+bc+ca,\quad Y=abc,
$$

where $B_K$ has total degree at most $K-1$ in $(X,Y)$. The correction $E_{Kj}$ makes the finite sum exactly crossing symmetric. For a fixed $j$ it tends coefficientwise to $1$ as $K$ increases.

### Data on a line

The denominator is $\prod_{i<K}L_i(X,Y)$, with $L_i=Y+iX+pi^2+i^3=(a+i)(b+i)(c+i)$. On the line $a=-j$, equivalently on the branch of $L_j=0$ parametrized by $b+c=p+j$, we have $bc=X+j(p+j)$. To match the coefficient of $1/(a+j)$ we need the numerator

$$
 D_j=(-1)^j j! (K-1-j)!\, Z_{Kj}\,
 \frac{(h-b)_j^2}{(h)_j^2}\,(b)_{K-1-j}(c)_{K-1-j}.
$$

Indeed the two denominator factors in $E_{Kj}$ remove the final $j+1$ factors in $(b)_K$ and $(c)_K$. Since $h-c=1-j-(h-b)$, the product $(h-b)_j(h-c)_j$ equals $(-1)^j(h-b)_j^2$. Consequently $D_j$ is a polynomial in $X$ of degree at most $K-1$, by pairing corresponding factors of $b$ and $c$.

### Compatibility

Two distinct lines $L_j=0$ and $L_k=0$ meet at $a=-j$, $b=-k$, $c=p+j+k$, with $X=-j(p+j)-k(p+j+k)$. At this point the two data $D_j,D_k$ agree. If $j+k<K-1$, both are zero. Otherwise

$$
 \frac{(h+k)_j}{(h)_j}=\frac{(h)_{j+k}}{(h)_j(h)_k},\quad
 (-k)_{K-1-j}=(-1)^{K-1-j}\frac{k!}{(j+k+1-K)!}.
$$

Combining the other two ascending products gives

$$
 (p+K-1)_j(p+j+k)_{K-1-j}
 =\frac{(p)_{K-1+j}(p)_{K-1+k}}{(p)_{K-1}(p)_{j+k}}.
$$

Every remaining factor is symmetric under $j\leftrightarrow k$.

### Extension and partial fraction identity

Start with the zero polynomial. After matching the first $r$ lines, restrict the difference between the desired datum $D_r$ and the current polynomial to $L_r=0$. It is a polynomial in $X$ of degree at most $K-1$. By compatibility it vanishes at each of the $r$ distinct intersection points with $L_i=0$ for $i<r$. Distinctness follows from strict increase of $i(p+r+i)$ in $i$. The restrictions of the $L_i$ are affine in $X$ with nonzero slopes $i-r$. Divide by their product on this line to get a polynomial $C_r(X)$ of degree at most $K-1-r$. Adding $C_r(X)\prod_{i<r}L_i(X,Y)$ fits the next datum, keeps the total degree bound, and leaves all earlier data unchanged.

For fixed $0<b<p$, substitute $c=p-b-a$ and clear the common denominator $(a)_K(b)_K(c)_K$. The numerator from the interpolation has degree at most $2K-2$ in $a$ because $X,Y$ have degree at most two. The numerator from the finite sum has the same bound because the two fractions in each pair have constant combined numerator $p-b+2j$. By construction they agree at $a=-j$ and $a=p-b+j$ for all $j<K$. These are $2K$ distinct real numbers, so the identity follows. This argument also works for $K=1$.

The two invariants satisfy

$$
 X=\ell^2(3-\sigma_2/2),\qquad Y=\ell^3(1-\sigma_2/2-\sigma_3).
$$

The denominator has positive constant term, so each homogeneous part belongs to the span of the corresponding monomials in $\sigma_2,\sigma_3$.

### Direct channel-pair expansion used in Lean

This second derivation gives crossing with a single univariate interpolation for each level. For clarity use the **inclusive** cutoff $L=K-1$ as in [StringDef.lean](../output/ScalarHull/StringDef.lean), where the Lean argument is called `K`. For a fixed $0\leq j\leq L$ set $x=b(p+j-b)$ and $x_{jk}=-k(p+j+k)$. The paired denominator simplifies to

$$
 (b+L-j)_{j+1}(p+L-b)_{j+1}=\prod_{k=L-j}^L(x-x_{jk}).
$$

Since $c=p+j-b$ on this residue, the product $(h-b)_j(h-c)_j=(-1)^j(h-b)_j^2$ expresses the numerator as a polynomial in $x$ of degree at most $j$. The $j+1$ nodes $x_{jk}$ are distinct. At $x=x_{jk}$ use $b=-k$ to evaluate the squared Pochhammer ratio. The channel pair satisfies

$$
 \frac{1}{y_k-u}+\frac{1}{y_k+y_j+u}=\frac{\ell(p+j+2k)}{x-x_{jk}}.
$$

The partial fraction expansion of $R_j E_{Kj}$ is therefore a sum of these channel pairs with coefficients $C_{jk}=0$ for $j+k<L$ and

$$
 C_{jk}=
 \frac{Z_{Kj}}{\ell(p+j+2k)}
 \left(\frac{(h+k)_j}{(h)_j}\right)^2
 \left(\prod_{\substack{L-j\leq i\leq L\\i\ne k}}(x_{jk}-x_{ji})\right)^{-1}
$$

otherwise. Set $m=j+k-L$ in the latter case. Factoring $x_{jk}-x_{ji}=(i-k)(p+j+k+i)$ gives

$$
 \begin{aligned}
 \prod_{i\ne k}(i-k)&=(-1)^m m! (L-k)!,\\
 (p+j+2k)\prod_{i\ne k}(p+j+k+i)&=\frac{(p+L)_{j+k+1}}{(p+L)_k}.
 \end{aligned}
$$

Both products use $L-j\leq i\leq L$. Thus the [two-channel weight](../output/ScalarHull/StringPairDef.lean) has the [symmetric form](../output/ScalarHull/StringPairWeight.lean)

$$
 C_{jk}=\frac{(L+1)^2 L!}{\ell}
 \left(\frac{(h)_{j+k}}{(h)_j(h)_k}\right)^2
 \frac{(p+L)_j(p+L)_k}{(p+L)_{j+k+1}}
 \frac{(-1)^m}{m!(L-j)!(L-k)!}.
$$

The sum $\ell S_K$ equals one half of the double sum over $0\leq j,k\leq L$ of $C_{jk}$ times the six ordered pairs of propagators in distinct channels at $y_j,y_k$. Indeed at a fixed $u$, the product of the $s$- and $t$-propagators splits using $s+t=-u$. Exchanging $j,k$ in the reversed orientation then gives precisely the two terms in the channel pair above. This proves crossing even though individual $C_{jk}$ can have either sign. Positivity is imposed on the limiting spectral residues.

## Limit at every order

Each $R_j$ has nonnegative coefficients. The denominator in $E_{Kj}$ is the product over $0\leq i\leq j$ of the paired factors

$$
 (K-1-i+\ell-\ell u)(K-1+i+2\ell+\ell u).
$$

Each pair has a positive constant and strictly negative linear and quadratic coefficients. Its reciprocal therefore has nonnegative coefficients and a convergent geometric expansion at $u_0=1/2$. For fixed $j$ the constant term of $E_{Kj}$ tends to $1$ and each higher coefficient tends to zero, by dividing every paired factor by $K^2$ and the numerator by $K^{2j+2}$.

Write $b_0=\ell/2$, $r_j=R_j(u_0)$ and $e_j=E_{Kj}(u_0)$. Then

$$
 r_j-r_{j+1}=r_j\frac{b_0(2(h+j)-b_0)}{(h+j)^2}
 \geq\frac{b_0r_j}{h+j}.
$$

Hence $\sum_j r_j/(\ell+j)<\infty$. Monotonicity and divergence of the harmonic series imply $r_j\to0$. At any fixed order $m$ the $u^m$ coefficient of $R_j E_{Kj}$ is bounded by $2^m r_j e_j$, and the corresponding coefficient of $R_j$ is bounded by $2^m r_j$. The propagator coefficients at any fixed order are bounded by a constant times $(\ell+j)^{-1}$.

To control $e_j$, observe that

$$
 e_0\leq\max(1,1/b_0)\max(1,1/(p-b_0)),\qquad
 \frac{e_j}{e_{j-1}}=
 \frac{(K-j)(p+K-2+j)}{(K-1-j+b_0)(p+K-1-b_0+j)}.
$$

For $b_0\geq1$ this ratio is at most $1$. If $b_0<1$ we use

$$
 e_j\leq e_0P_j,\qquad P_j=\prod_{i=1}^j\frac{K-i}{K-1-i+b_0}.
$$

For $K\geq4$ and $j\leq K/2$, $P_j\leq (K-1)/(K-1-j)\leq3$. For the remaining indices use the telescoping identity

$$
 (K-1-j+b_0)P_j-(K-2-j+b_0)P_{j+1}=b_0P_j
 \quad (0\leq j<K-1),
$$

which gives $\sum_{j<K}P_j=(K-1+b_0)/b_0\leq K/b_0$. Thus the upper half contributes at most $2e_0r_{\lfloor K/2\rfloor}/b_0$ to $\sum_{j<K}r_j e_j/(\ell+j)$, which tends to zero. On the lower half apply dominated convergence with the summable bound above. This proves the coefficientwise limit $\ell S_K\to M$. At each order the span of invariant monomials is a finite-dimensional closed subspace of the space of homogeneous polynomials. Therefore $M$ has the required crossing property.

## Positive Legendre expansion

Fix a level $n\geq0$. The unnormalized square root of its residue, written in the angular variable, is

$$
 Q_n(z)=\left(\frac{1-n+(n+\ell)z}{2}\right)_n
 =\prod_{i=0}^{n-1}(y-i),\qquad y=\frac{(n+\ell)z+n-1}{2}.
$$

The equally spaced roots permit a direct use of the Gram recurrence, the symmetric uniform-grid instance of the [Hahn recurrence](https://dlmf.nist.gov/18.22). [Gram.lean](../output/ScalarHull/Gram.lean) proves the recurrence and comparison directly from the finite products. The following calculation includes the terminal degree $n$ at which the polynomial vanishes at every grid point.

### Finite recurrence

Let $f_j(y)=\prod_{i<j}(y-i)$ and define

$$
 A_{k,j}=(-1)^{k-j}\frac{\binom{k}{j}\binom{k+j}{j}}{\binom{2k}{k}}\prod_{j<i\leq k}(n-i),\qquad
 F_k(y)=\sum_{j=0}^k A_{k,j}f_j(y),\qquad 0\leq k\leq n.
$$

Use zero coefficients outside the summation interval. We have $F_0=1$, $F_1=y-(n-1)/2$ when $n\geq1$, and $F_n=f_n$, since the product for $j<n$ contains $n-n$.

For $1\leq k<n$, $0\leq j\leq k$, and $D=A_{k,j}\ne0$, the ratios are

$$
 \begin{aligned}
 A_{k+1,j}/D&=-\frac{(n-1-k)(k+1+j)(k+1)}{2(2k+1)(k+1-j)},\\
 A_{k,j-1}/D&=-\frac{(n-j)j^2}{(k+1-j)(k+j)},\\
 A_{k-1,j}/D&=-\frac{2(2k-1)(k-j)}{k(n-k)(k+j)}.
 \end{aligned}
$$

Substitution, together with $y f_j=f_{j+1}+j f_j$ and the leading coefficient $A_{k,k}=1$, gives

$$
 F_{k+1}=\left(y-\frac{n-1}{2}\right)F_k
 -\frac{k^2(n^2-k^2)}{4(4k^2-1)}F_{k-1}.
$$

### Comparison

Let $q_k(z)=(2/(n+\ell))^k F_k(y)$ and let $L_k$ be the monic Legendre polynomial. Both start with $1,z$. With $\beta_k=k^2/(4k^2-1)$ for $k\geq1$, their recurrences read

$$
 q_{k+1}=zq_k-\beta_k\frac{n^2-k^2}{(n+\ell)^2}q_{k-1},
 \qquad
 L_{k+1}=zL_k-\beta_k L_{k-1}.
$$

Write $q_k=\sum_{d=0}^k c_{k,d}L_d$ with out-of-range coefficients zero. We prove by induction that $c_{k,d}\geq0$ and $c_{k,d+1}\geq c_{k-1,d}$ for $k\geq1$. The claim holds for $k=1$. At the next step

$$
 c_{k+1,d}=c_{k,d-1}+\beta_{d+1}c_{k,d+1}
 -\beta_k\frac{n^2-k^2}{(n+\ell)^2}c_{k-1,d}.
$$

When $d<k$, the second term dominates the subtracted term because $\beta_j$ is decreasing for $j\geq1$ and $(n^2-k^2)/(n+\ell)^2\leq1$. When $d\geq k$ the subtracted term vanishes. Thus $c_{k+1,d}\geq c_{k,d-1}\geq0$. The same recurrence only connects opposite parities between adjacent degrees. In particular $Q_n$ has a nonnegative Legendre expansion supported on the parity of $n$ because the leading coefficients of the standard Legendre polynomials are positive.

Squaring and dividing by $(h)_n^2$ gives $R_n$. Nonnegative Legendre product linearization preserves positivity and gives even support. The factor $y_n^2(5P_0/3+P_2/3)$ used in equation (4) of the manuscript also preserves it.

## Connection to the threshold

For $H_n(u)=2(y_n^2+y_nu+u^2)R_n(u)$ write $H_n=\sum_d h_{nd}P_d(1+2u/y_n)$. At every fixed derivative order $a$, nonnegativity yields

$$
 \sum_d h_{nd} v_{d,a}=y_n^a[u^a]H_n(u)
 \leq C_a y_n^{a+2}r_n.
$$

Thus for $q\leq k-2$ the absolute sum weighted by $y_n^{-k-1}$ is bounded by a constant times $\sum_n r_n/y_n<\infty$. This also justifies the scalar removal and normalization in equations (8)–(12) of the [manuscript](../input/manuscript/work/positive-witness.md). The marked spin-two weight is $1/(3Z_\ell)$ with $Z_\ell$ the total nonscalar dispersive mass. The first level alone contributes $1/3$. Choosing $\ell=1/(\mu-1)$ therefore provides a positive marked weight for every $\mu>1$. These conclusions concern the weight clause. The hull exclusion is a separate argument.

## A quantitative bound for all finite thresholds

The preceding construction also gives a direct estimate that bypasses the large-gap gamma asymptotic in [the endpoint argument](../input/manuscript/work/threshold-obstruction.md). Write $r_j^0=R_j(0)$. For $j\geq1$,

$$
 \frac{2r_j^0}{y_j}< r_{j-1}^0-r_j^0.
$$

After substituting the ratio $r_j^0/r_{j-1}^0$, the required strict sign is

$$
 (j+\ell)(2j-1+2\ell)-2(j-1/2+\ell/2)^2
 =j-1/2+2j\ell+3\ell^2/2>0.
$$

Keeping the first two levels and telescoping from $j=2$ gives

$$
 M(0,0)<2+\left(1+\frac{2\ell}{1+\ell}\right)r_1^0
 =2+\frac{1+\ell}{1+3\ell}.
$$

The strict inequality already follows by keeping the strict deficit of the $j=2$ term. Removing the light scalar gives $Z_\ell\leq M(0,0)-5/3$. Therefore, for $\ell=1/(\mu-1)$,

$$
 \beta_\mu\geq\frac{1}{3Z_\ell}>
 \frac{1+3\ell}{4+6\ell}=\frac{\mu+2}{4\mu+2}>\frac14.
$$

In particular $\beta_\mu>2/5$ for $1<\mu\leq2$. This argument supplies a lower bound at each finite threshold. The limiting upper bound in the endpoint argument requires additional work.

## Optional endpoint argument

This mathematical observation is independent of the finite-threshold proof. It gives a way to recover the missing first moment and the upper bound in [the endpoint argument](../input/manuscript/work/threshold-obstruction.md) from (T4). No Lean verification of this step is claimed here.

Let $\nu_i$ be the high-mass remainder laws of the nonnegative variable $x=j(j+1)/y$, with total masses tending to $1-b$. Assume their moments of order $r\geq2$ converge to $3b(r!)^2$ as in (T4). The reference law $Q$ of the product of two independent mean-one exponentials has moments $(r!)^2$ by integration by parts. A bound on the second moment bounds the first. Choose a subsequence with first moments tending to $m$.

For $c=1/8$ and $N\geq1$ set

$$
 T_N(x)=\prod_{j=1}^N(1+\mathrm{i}c\sqrt{x}/j),\qquad
 A_N(x)=|T_N(x)|^2,\qquad
 D_N(x)=\frac{\operatorname{Im}T_N(x)}{c\sqrt{x}\sum_{j=1}^N 1/j}.
$$

Only odd powers of $\sqrt{x}$ occur in the imaginary part. Thus $D_N$ is a polynomial in $x$ with $D_N(0)=1$. Telescoping $\operatorname{Im}T_j-\operatorname{Im}T_{j-1}=c\sqrt{x}\operatorname{Re}T_{j-1}/j$ shows $|D_N|\leq\sqrt{A_N}$ for all $x\geq0$.

For $s=c\sqrt{x}$ and $q=\lceil s\rceil\geq1$, the product of the first $\min(N,q)$ factors of $A_N$ is bounded by

$$
 \prod_{j=1}^q(1+q/j)^2=\binom{2q}{q}^2\leq16^q.
$$

The logarithm of the remaining product is at most $\sum_{j>q} q^2/(j(j-1))=q$. Consequently $A_N\leq \exp(4(s+1))$ including at $x=0$. The harmonic denominator now forces $D_N(x)\to0$ pointwise for $x>0$.

For any fixed $t\in\mathbb R$ define the nonnegative polynomial

$$
 P_{N,t}(x)=(2D_N(x)-D_N(x)^2)^2(1+tx)^2.
$$

Its constant term is $1$ and its linear term is $2tx$ because $2D_N-D_N^2=1-(1-D_N)^2$. With $x=uv$, $u,v>0$, the bound $A_N\geq1$ gives

$$
 e^{-u-v}P_{N,t}(uv)\leq9 e^{8-(u+v)/2}(1+tuv)^2,
$$

using $\sqrt{uv}\leq(u+v)/2$. This is integrable. Hence $\int P_{N,t}\,dQ\to0$ by dominated convergence. Taking the subsequential limit of the integrals against $\nu_i$ at **fixed** $N,t$ first gives

$$
 0\leq1-4b+2t(m-3b)+3b\int P_{N,t}\,dQ.
$$

Then $N\to\infty$ gives $1-4b+2t(m-3b)\geq0$ for every $t$. Thus $b\leq1/4$ and every first-moment cluster point equals $3b$, without a moment-determinacy argument. Together with (T4) this suffices for the coefficient limit in (T8). Identifying the entire remainder law in (T6) is a separate assertion.
