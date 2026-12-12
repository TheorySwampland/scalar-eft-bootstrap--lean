# 三质量面上的凸包反证

这是为 [Atlas #102 的锁定题面](../input/comparator/problem/0102-scalar-eft-moment-convex-hull/statement.md) 推导的另一条数学路线。下文给出推导，Lean 进度另见 [STATE.md](STATE.md)。记号以 [F1–F7](../input/comparator/problem/0102-scalar-eft-moment-convex-hull/source/scalar-eft-convex-hull-refinement-2026-10-22.md) 为准。

[原稿](../input/manuscript/output/result.md)在两质量面上构造极点，再用正阈值权的数值下界排除生成元。这里改用质量平方 $1,2,3$，让后两处之间的一个双留数为负。最轻点上的正贡献足以保证全自旋正性，却能相对该负留数任意小。这个性质给出

$$
\beta_2>0\quad\Longrightarrow\quad C_0\not\subseteq
\overline{\operatorname{conv}}\{S_\lambda e:\mu>1,\ \lambda\ge1,\ e\in E_\mu\}.
$$

反设题面合取命题即可使用 $\beta_2>0$，所以这一蕴含足以无条件推出合取命题的否定。它本身不证明任意阈值的正权，也不需要原稿的数值下界或最优解存在性。原稿的 [正权论证](../input/manuscript/work/positive-witness.md) 另有独立的形式化范围。

## 一个有限坐标检验

令 $z=1/y$，$v_n=v_{j,n}$，$A(r,n)=a_{r+n,n}$。在 $r\ge2$ 时，F3 规定 $A$，而 F1 给出 $A(r,n)=A(n,r)$。设三个质量上的角矩为

$$
H_i(n)=\int_{\{y=i\}}z^nv_n\,dp,\qquad i=1,2,3.
$$

稍后用插值把同一计算推广到系数极限。对于角矩行 $h$，F3 的单质量贡献为

$$
T_{z,h}(r,n)=z^{r-2}
\left(h(n)+\sum_{a=0}^n\binom{r+n-a}{n-a}(-1)^{r+n-a}z^{n-a}h(a)\right).
$$

三质量条件正是 $A(r,n)=\sum_i T_{1/i,H_i}(r,n)$。令 $E_s,E_u$ 分别将 $r,n$ 换成前一个整数，负指标值取零。定义

$$
F=(1+E_s+E_u)(2+E_s+E_u)(3+E_s+E_u)A,\qquad
B_i=(1+i+E_u)(2+i+E_u)(3+i+E_u)H_i.
$$

对 $z=1/i$，$T$ 的求和部分由 Pascal 恒等式被 $i+E_s+E_u$ 消去，直接项 $z^{r-2}h(n)$ 的 $E_s$ 作用则等于乘 $i$。三个算子可交换。因此当 $r,n\ge5$ 时，

$$
F(r,n)=\sum_i i^{2-r}B_i(n)=F(n,r).
$$

每次移位只减一个指标，所用的 F3 方程均在完整要求内。定义

$$
\begin{aligned}
J(n)&=F(5,n)-3F(6,n)+2F(7,n),\\
W(A)&=-32\,\bigl(J(5)-4J(6)+3J(7)\bigr),\\
d_i&=B_i(5)-3B_i(6)+2B_i(7).
\end{aligned}
$$

第一行沿两个指标分别展开得

$$
J(n)=\tfrac{2}{243}B_3(n)=d_1+2^{2-n}d_2+3^{2-n}d_3.
$$

所以 $W=d_2$。$W$ 只含有限多个系数，连续且线性。

若 $H_1(n)=0$ 对所有 $n\ge3$ 成立，取

$$
K(n)=F(5,n)-5F(6,n)+6F(7,n)=2B_1(n).
$$

此时 $K(6)=K(7)=K(8)=0$。交换指标后 $K$ 仍是 $1,2^{2-n},3^{2-n}$ 的线性组合，因此由这三个等比数列的共同递推得到

$$
K(5)=6K(8)-11K(7)+6K(6)=0.
$$

又 $B_1(5)=H_1(2)$，故 $H_1(2)=0$。在 $y=1$，$v_2\ge v_1\ge6$，从而 $H_1(1)=H_1(0)=0$。于是 $d_1=0$。由 $H_3\ge0$ 知 $J(n)\ge0$，除以 $2^{2-n}$，再让 $n\to\infty$，得到

$$
W=d_2\ge0.
$$

这是无轻端或轻端仅有自旋二时的符号约束。它不要求先证明有限质量谱的唯一性。

[Face.lean](../output/ScalarHull/Face.lean) 中的内部移位按输入的最低指标开始计数，记作 $\mathrm{filtered}(A)(r,n)=F(r+3,n+3)$。公开的 `test_eq_rowTest` 断言

$$
W=H_2(2)+9H_2(3)+13H_2(4)-57H_2(5)-86H_2(6)+120H_2(7).
$$

`light_two_eq_zero` 对应 $K$ 的递推，`test_nonneg` 从 $H_1=0$ 与 $H_3\ge0$ 得到 $W\ge0$。三者都以三行分解和交叉对称为条件。

## 系数闭包上的三质量面

为说明极限中的角矩从何而来，给原始可行点附加坐标

$$
M_{k,n}=\int z^k z^nv_n\,dp,\qquad k,n\ge0.
$$

记 $X=zj(j+1)$。[Atlas 基线](../input/comparator/problem/0102-scalar-eft-moment-convex-hull/source/entry.md) 中的交叉零关系给出每阶 $\int X^q\,dp$ 的一致上界。其机制是对 $q\ge3$ 取 $w_{j;q+2,q}-w_{j;q+2,2}$，对 $q=2$ 取 $w_{j;4,2}-3w_{j;4,0}$。这些多项式关于 $j(j+1)$ 的首项均为 $2[j(j+1)]^q/(q!)^2$，乘 $z^q$ 后的低阶项由较小阶矩控制。F3 的绝对可积性先给差式可积，再由强制增长得到所需矩界。由于 $0\le z^nv_n\le X^n/(n!)^2$，附加坐标和它们的二次矩都逐项一致有界。$A(r,n)$ 在 $r\ge2$ 时也是有限个 $M$ 的线性组合，因此所需坐标可在紧的实区间直积中取闭包。

令 $t=z^2$，$t_i=i^{-2}$，$f(t)=\prod_i(t-t_i)$，$l_i$ 为三个节点的 Lagrange 基多项式。取

$$
G=\int f(t)^2\,dp,\qquad E=\int l_1(t)^2\,dp.
$$

由 $A(2k+2,0)=2\int t^k\,dp$，两者均为非负、连续的有限坐标线性型。[Exposure.lean](../output/ScalarHull/Exposure.lean) 为使用整数系数，分别取 `defect` $=1296G$ 和 `marker` $=576E$。三质量面由 $G=0$ 切出。在带附加矩的闭包里定义

$$
H_i(n)=\int l_i(t)^2 z^nv_n\,dp.
$$

此处积分代表有限个 $M$ 的线性组合，无须先有极限测度。任意在 $z=1,1/2,1/3$ 消失的多项式 $P(z)$ 在 $[0,1]$ 上满足 $|P(z)|\le c_P|f(z^2)|$，因为额外的因子 $z+1/i$ 各自有正下界。于是 Cauchy–Schwarz 给出

$$
\left|\int P(z) z^nv_n\,dp\right|\le C_{P,n}\sqrt G.
$$

取 $P(z)=z^k-\sum_i i^{-k} l_i(z^2)^2$，即得面上的精确插值 $M_{k,n}=\sum_i i^{-k}H_i(n)$。代入 F3 即得前节的三质量等式。$H_i(n)$ 皆非负，$H_1(0)=E$。同理，可在含 $l_1^2$ 的每个积分中用 $z=1$ 处的常数替代任意额外的 $z$ 因子。比如用 $z^2 v_2\ge z^2 v_1\ge 6z^2$ 即得 $H_1(2)\ge H_1(1)\ge6E$。

实际形式化只需对 $P(z)=z^k(z-1)(2z-1)(3z-1)$ 应用上界。这给出 [Interpolation.lean](../output/ScalarHull/Interpolation.lean) 的 `Recur` 条件

$$
6M_{k+3,n}-11M_{k+2,n}+6M_{k+1,n}-M_{k,n}=0.
$$

`interpolate` 通过 mathlib 的 `LinearRecurrence.eq_iff_eqOn_range_order` 从前三项恢复整个序列。为固定 $n$ 简记 $m_k=M_{k,n}$。前三项的反解为

$$
H_1=\tfrac12(6m_2-5m_1+m_0),\quad H_2=-12m_2+16m_1-4m_0,\quad
H_3=\tfrac92(2m_2-3m_1+m_0).
$$

`disp_interpolate` 给出所需的 F3 分解。`heavy_eq` 将 $H_3$ 化为平方多项式 $\tfrac{81}4(z-1)^2(2z-1)^2$ 对应的矩。`light_even_sq_eq` 给出 $H_1$ 的偶次平方表达式，即 $l_1(z^2)^2=(36z^4-13z^2+1)^2/576$ 对应的矩。`tendsto_light` 说明 $M_{k,n}\to H_1(n)$。

## 联合闭包和分组

设 $\beta_2>0$，取 $c=3/2$。把原始标记测度在缩放 $\lambda$ 后分为两组。第一组满足 $\mu\le c,\lambda\le c$，第二组满足 $\mu>c$ 或 $\lambda>c$。缩放将 $y$ 换成 $\lambda y$，原概率和全阶可积性保留，每个系数乘以 F7 的因子。

* 第一组的标记原子位于 $z\ge2/3$，故 $E\ge m b$，其中 $m=\min_{t\in[4/9,1]}l_1(t)^2>0$。固定 $\mu,\lambda$，在原题的系数与标记权的联合闭包里取 $b=\beta_\mu$ 时，此式仍成立。由 $G_2\subseteq G_\mu$ 得 $\beta_\mu\ge\beta_2$。故所有此组的缩放极限最优点均有 $E\ge m\beta_2>0$。
* 第二组的所有自旋 $j\ge4$ 满足 $z\le2/3$。对 $n\ge3$，$v_{2,n}=0$，故 $z^nv_n$ 仅由这些自旋贡献。于是 $M_{k+1,n}\le\tfrac23 M_{k,n}$。这个不等式随附加矩坐标的闭包保留。固定 $\mu,\lambda$ 的每个极限最优点都可以这样提升，因为附加坐标在紧集内，投影闭集仍闭。此步从带标记的联合闭包出发，未要求达到最优值的原始测度存在。

### Lean 所用的连续不等式

[Compact](../output/ScalarHull/Compact.lean) 和 [Hull](../output/ScalarHull/Hull.lean) 直接在附加矩的紧闭包上证明一个统一不等式。写 $G_*=1296G$、$B=576E$，与上述两个整数系数观测量一致。令 $\Delta_{k,n}=6M_{k+3,n}-11M_{k+2,n}+6M_{k+1,n}-M_{k,n}$。对任意实数 $t$，由平方非负和 $0\le z\le1$ 有

$$
2t\Delta_{k,n}\le C_n+t^2G_*,
\qquad C_n\ge\sup_p\int (z^nv_n)^2\,dp.
$$

右侧的 $C_n$ 由全阶矩界给出。固定任意 $t$ 的不等式可传至附加矩闭包。若 $G_*=0$ 而 $\Delta_{k,n}\ne0$，取 $t=(C_n+1)/(2\Delta_{k,n})$ 即矛盾。这样在闭包上证明了全部递推。

在满足第二组矩不等式的闭子集上，$G_*=0$ 时令 $k\to\infty$，得到 $H_1(n)\le\tfrac23H_1(n)$，故 $H_1(n)=0$ 对所有 $n\ge3$ 成立。上述插值和符号检验给出 $W\ge0$。对任意 $\eta>0$，开集 $\{W+L G_*>-\eta\}$（$L\ge0$）递增并覆盖该紧子集，所以可固定一个 $L$，使 $W+L G_*\ge-\eta$ 在整个子集上成立。

在所有附加矩的紧闭包上先取 $M\ge0$ 使 $W\ge-M$，固定 $K=M/\beta_2$。第一组中 $B\ge b$，又 $\beta_\mu\ge\beta_2$。合并两组可知，对每个原始标记点及每个 $\lambda\ge1$，

$$
W(S_\lambda g)+K B(S_\lambda g)+L G_*(S_\lambda g)
  +K|\beta_\mu-b|\ge-\eta .
$$

这里 $K$ 与 $\eta$ 无关，$L$ 可依赖 $\eta$，二者均可统一用于所有 $\mu,\lambda$。固定 $\mu,\lambda$，左端在 $(g,b)$ 上连续，不等式先进入原题的联合闭包。再令 $b=\beta_\mu$，最后一项消去。余下的不等式定义系数空间中的闭半空间，故覆盖完整闭凸包。取其中 $G_*=0$ 的点，再令 $\eta\downarrow0$，得到

$$
W+KB\ge0.
$$

这里不需要原始最优测度存在，也允许一般系数极限中的质量或自旋逃逸。虽然 $W,B,G_*$ 只使用有限坐标，第二组的符号检验依赖全阶矩。形式证明不假设有限阶投影的极点性质。

## 三质量谱

取任意 $\varepsilon>0$，令

$$
C=\begin{pmatrix}
0&0&\varepsilon\\
0&1&-1\\
\varepsilon&-1&D
\end{pmatrix}.
$$

本节 $C$ 表示对称双留数矩阵。令 $s+t+u=0$，三变量的求和按位置计数，定义

$$
\mathcal A=\tfrac12\sum_{i,m=1}^3 C_{im}
\sum_{\substack{v,w\in\{s,t,u\}\\v\ne w}}
\frac1{(i-v)(m-w)}.
$$

其在 $s=i$ 的 $(i-s)^{-1}$ 系数为

$$
R_i(u)=\sum_{m=1}^3 C_{im}\left(\frac1{m-u}+\frac1{m+i+u}\right).
$$

写 $x=1+2u/i$。每对括号等于

$$
\frac4i\sum_{k\ge0}\frac{x^{2k}}{(1+2m/i)^{2k+1}}.
$$

各行的偶幂级数均可取非负。第一行只有正项。第二行由 $3^{-2k-1}-4^{-2k-1}>0$ 得到。第三行令 $p=2k+1$，要求

$$
\varepsilon(3/5)^p-(3/7)^p+D(1/3)^p\ge0.
$$

因 $(5/7)^p\to0$，只需对有限个 $k$ 取足够大的 $D\ge0$。每一行的系数都由某个几何衰减序列控制。

令 $P_j$ 为 Legendre 多项式。由 $xP_j=((j+1)P_{j+1}+jP_{j-1})/(2j+1)$，$x^{2k}$ 展为 $j\le2k$ 的非负偶自旋组合，系数和为一。因此

$$
R_i(u)=\sum_{j\ \mathrm{even}}r_{ij}P_j(1+2u/i),\qquad r_{ij}\ge0.
$$

$R_1$ 的 $x^2$ 项给出严格正的自旋二贡献。对任意固定阶数 $q$，每个 $k$ 块中 $v_{j,q}$ 由 $(2k+q)^{2q}/(q!)^2$ 控制，故几何衰减允许逐项求所有角矩并保证每个 F3 核的绝对可积性。

减去 $\sum_i r_{i0}\sum_{v=s,t,u}(i-v)^{-1}$ 以移除标量。设

$$
N=\sum_{i=1}^3 i^{-3}\sum_{j=2,4,\ldots} r_{ij}>0,\qquad
p=\frac1N\sum_{i=1}^3 i^{-3}\sum_{j=2,4,\ldots}r_{ij}\delta_{(j,i)}.
$$

这是一份全阶共用的概率测度。减去标量后的振幅仍交叉对称。每个齐次部分可写为 $s^2+t^2+u^2,stu$ 的多项式，这也可通过 $\prod_{v=s,t,u}(i-v)=i^3-i(s^2+t^2+u^2)/2-stu$ 展开验证。固定 $u$ 取关于 $s$ 的部分分式，除与 $s$ 无关的项外，结果正是

$$
\sum_i(R_i(u)-r_{i0})
\left(\frac1{i-s}+\frac1{i+s+u}\right).
$$

取系数并除以 $N$ 得 F3 的 $T_{1/i,H_i}$，其中 $H_i(n)=[u^n]\bigl(R_i-r_{i0}\bigr)/(Ni^3)$。$A(2,0)=2$ 给出 F1 的 $g_{1,0}=1$。因此见证在原始可行集内，$G=0$。

[Rational.lean](../output/ScalarHull/Rational.lean) 中 `rationalSeries` 按双留数展开。`pair` 计入六个有序通道对，因此两个对角项分别乘 $1/2$ 与 $D/2$。`rational_rows` 对任意标量扣除量 $a,b,c$ 和归一化参数 $N$ 给出同一系数向量的全部行等式。这条代数恒等式本身不要求 $N>0$。验证概率测度时必须另取 $a=r_{10},b=r_{20},c=r_{30}$ 并证明 $N>0$。

## 违反凸约束

第一行 $R_1(0)=7\varepsilon/12$，给出 $E\le 7\varepsilon/(12N)$。第二行乘 $(3+u)(4+u)(5+u)$ 后，所有负向极点消失，标量项只生成三次多项式。$B_2(5)-3B_2(6)+2B_2(7)$ 消去正向极点 $2$，只剩 $C_{23}=-1$ 的贡献，

$$
W=-\frac{(3+3)(4+3)(5+3)}{8N}
\left(\frac1{3^6}-\frac3{3^7}+\frac2{3^8}\right)
=-\frac{28}{2187N}.
$$

这是 `rowTest_rational` 的计算。因为 $B=576E\le336\varepsilon/N$，取 $\varepsilon=1/(100000(K+1))$ 即得 $W+KB<0$，矛盾。这里 $D$ 及归一化 $N$ 可随 $\varepsilon$ 改变，最后比较中同一 $N>0$ 从两边消去。
