# Atlas 0102 · 证明索引和复用界面

[锁定定义](ResearchAtlas/Atlas0102ScalarEftMomentConvexHull/Definition.lean) · [题面](../input/comparator/problem/0102-scalar-eft-moment-convex-hull/statement.md) · [原稿](../input/manuscript/output/result.md) · [声明与核验](../work/verification.md) · [进度](../work/STATE.md)

## 结论与证明分支

原题是一个合取命题。第一款要求每个有限实阈值 $\mu>1$ 的最优标记权 $\beta_\mu$ 都为正。第二款声称完整的系数体由所有阈值的极限最优点经有限质量缩放、有限凸组合与逐系数闭包生成。

* [Solution](Solution.lean) 保留原命名空间和原定理名。反设合取命题后只取第一款在 $\mu=2$ 处的实例。三质量族随即反驳第二款。此证明不依赖另一条正权分支。
* [Supplement](Supplement.lean) 将正权分支接回三质量族，分别表述原始可行反例及穷尽等式的失败。[Inclusion](ScalarHull/Inclusion.lean) 还给出反向包含，合成后得到严格包含。使用正权分支的显式严格下界 $\beta_\mu>(\mu+2)/(4\mu+2)$。其推论包括任意有限阈值的 $\beta_\mu>1/4$ 和 $1<\mu\le 2$ 时的 $\beta_\mu>2/5$。单位间距见证依次给出后一范围内的 $\beta_\mu\ge9/20$ 和 $\beta_\mu\ge360/719>1/2$。
* 这里的三质量族替代原稿式 (1)–(6) 中的二质量极点。原稿中 $M=100$ 的特定数值、极点唯一性、$\mu\to\infty$ 的上界和所有最优点的端点收敛都未包含在上述声明中。

**English summary.** The comparator theorem negates the conjunction. Its proof uses threshold-two positivity solely as a consequence of assuming that conjunction. The independent tower construction gives a strict lower bound at every finite threshold. Combining the two arguments yields one raw feasible vector outside the full closed convex hull. Convexity of the raw projection and continuity of the mass scaling prove the reverse inclusion. The three-shell construction changes the witness used in the manuscript while preserving the problem, its topology and every quantifier. The claims concern the formal class of positive moments in four dimensions.

## 坐标约定

Let $y$ denote mass squared and $z=1/y$. The two grid indices are exponents $(r,n)$ in $s^r u^n$. Thus $k=r+n$, $q=n$ and $r\ge2$. The spin is $j=2(i+1)$, where $i$ is the first coordinate of a spectral point. Define

$$
 A(r,n)=a_{r+n,n},\qquad V_n=z^n v_{j,n},\qquad M(d,n)=\int z^d V_n\,dp .
$$

In Lean these are `coeffGrid`, `wave`, and `mixed`. The projection `disp` sends $M$ to the signed equations. An individual row `pole z h` contributes

$$
 z^{r-2}\left(h_n+\sum_{i=0}^n(-1)^{r+n-i}\binom{r+n-i}{n-i}z^{n-i}h_i\right).
$$

If $R(u)$ is a residue, then $h_n=z^3[u^n]R(u)$ before normalization. This accounts for the power $y^{-3}$ in the probability measure. The first two $s$-rows of a dispersive representation are never used to impose extra equations.

## 原稿与实现

| 原稿或定义 | Lean 入口 | 可复用结论 / Reusable statement |
| --- | --- | --- |
| F1 | [Crossing](ScalarHull/Crossing.lean) · `coeffGrid_symm`, `coeffGrid_scaleMass` | 齐次反射给出两指标对称。Scaling, linearity and continuity hold at every degree. |
| F2–F3 | [Basic](ScalarHull/Basic.lean) · `legendreCoefficient_eq_choose`, `integral_moment_eq_disp` | 包含阶乘零尾。Absolute integrability of all waves suffices for every signed equation. |
| Atlas B1–B2 | [Bound](ScalarHull/Bound.lean) · `wave_one_sq_bound`, `uniform_wave_pow` | 一阶角矩 $X=j(j+1)/y$ 的二次矩至多 64。All integral powers of each wave are uniformly bounded. |
| 原稿式 (2) 的正性步骤 | [Legendre](ScalarHull/Legendre.lean) · `LegPositive.mul`, `evenCoeff_hasSum` | Tau Ceti 乘积公式给出偶幂非负自旋展开。One choice of spin weights works at every Taylor order. |
| 原稿式 (1) 的替代构造 | [Invariant](ScalarHull/Invariant.lean), [Propagator](ScalarHull/Propagator.lean), [Rational](ScalarHull/Rational.lean) | 显式六项通道和给出双留数。Finite-degree algebra constructs a single vector of invariants for the full formal series. |
| 原稿式 (3) | [GeometricWave](ScalarHull/GeometricWave.lean) · `matrix_spectra`, [Feasibility](ScalarHull/Feasibility.lean) · `feasible_three` | 非负双和、去标量及三层共同归一化。A single Borel probability measure satisfies all orders. |
| 原稿式 (5) | [Exposure](ScalarHull/Exposure.lean), [Compact](ScalarHull/Compact.lean) · `grid_recur` | 用三个节点的消失多项式。The vanishing forward defect enforces the same recurrence in every mixed column. |
| 原稿式 (6) 的替代检验 | [Face](ScalarHull/Face.lean), [Interpolation](ScalarHull/Interpolation.lean) · `test_nonneg_of_interpolation` | 交叉消去负通道，三个几何模态分离。The heavy column gives a sign test without spectral uniqueness. |
| F5–F7 | [Scale](ScalarHull/Scale.lean), [Hull](ScalarHull/Hull.lean) · `hull_sign` | 标记点和余量随质量一起缩放。The discrepancy in the marked weight is retained until the optimal joint slice is taken. |
| 原稿式 (4) 的替代比较 | [Witness](ScalarHull/Witness.lean) · `three_mass_family`, `raw_violation` | 中间行给出 $-28/(2187N)$。The light marker can be made arbitrarily small compared with this negative value. |
| 原稿式 (7) 及正权见证 (1)–(5) | [Gram](ScalarHull/Gram.lean), [GramLegendre](ScalarHull/GramLegendre.lean), [StringPair](ScalarHull/StringPair.lean) | 离散 Gram 递推排除负偏波。Symmetric pair weights give exact crossing at each corrected finite cutoff. |
| 正权见证 (6)–(10) | [Correction](ScalarHull/Correction.lean), [TriangleApply](ScalarHull/TriangleApply.lean), [InvariantLimit](ScalarHull/InvariantLimit.lean) | 分开控制截断的低半段与移动尾部。Each projected homogeneous slice is a closed finite-dimensional image. |
| 正权见证 (11)–(13) | [AtomSeries](ScalarHull/AtomSeries.lean), [Tower](ScalarHull/Tower.lean), [Positive](ScalarHull/Positive.lean) | 先按层去标量，再以一个常数归一化。The remainder has zero mass below the second level. |

## 分离原理

We write $G$ for the integer normalization $G_*$ in the [three-mass derivation](../work/three-mass.md). The code takes $G=\int [(z^2-1)(4z^2-1)(9z^2-1)]^2\,dp$ and $B=576E=\int[(4z^2-1)(9z^2-1)]^2\,dp$. Both are linear combinations of forward coefficients and the marked weight gives the lower bound $B\ge b$ when the scaled mark lies at $z\ge 2/3$. On the face $G=0$, the test $W$ is the middle angular row paired with the weights $(1,9,13,-57,-86,120)$ at degrees 2 through 7. Although this test is finite, its sign uses all higher moments.

The formalization uses a compactness argument before taking the convex hull. For the high-threshold or high-scaling group, $G=0$ implies $W\ge0$. For every tolerance $\eta>0$ compactness yields a single $L\ge0$ such that $W+LG\ge-\eta$ throughout that group. For the remaining group the mark controls the possibly negative $W$. A common $K\ge0$ gives

$$
 W+KB+LG+K\lvert\beta_\mu-b\rvert\ \ge -\eta .
$$

This inequality is continuous in the pair $(g,b)$ at fixed threshold and scaling. On the optimal joint slice the discrepancy vanishes. The remaining inequality defines a closed half-space in coefficient space, so it contains every finite convex combination and its closure. Setting $G=0$ and then removing $\eta$ gives $W+KB\ge0$.

对任意这样的 $K$，取 $e=1/(100000(K+1))$。双留数矩阵的非零上三角元为 $C_{13}=e,C_{22}=1,C_{23}=-1,C_{33}=D$。重端靠 $e(3/5)^{2k+1}$ 控制足够大的 $k$，有限余项用同一个 $D$ 抵消。轻端 $B\le336e/N$，中间行 $W=-28/(2187N)$，所以 $W+KB<0$。两个量都取自同一个 $N>0$。无需知道达到最优权的原始测度。$K$ 来自紧性，$D$ 由有限多个不等式选取。反例是带存在性证明的参数族，未计算一组特定数值参数。

## 正权构造

For $\ell=1/(\mu-1)$ use the masses $y_j=1+j/\ell$ of the [positive witness](../input/manuscript/work/positive-witness.md). Write $r_j=R_j(0)$ and $M_\ell=\sum_j2r_j/y_j$. The strict inequality $2r_{j+1}/y_{j+1}<r_j-r_{j+1}$ bounds the tail. Retaining the first difference exactly gives $M_\ell<3-2\ell/(1+3\ell)$. Removing the scalar at the first level alone discards $5/3$. The surviving isolated spin-two residue is $1/3$. Therefore the normalized mark is greater than $(1+3\ell)/(4+6\ell)=(\mu+2)/(4\mu+2)$.

At $\ell=1$, [StringWeightOne](ScalarHull/StringWeightOne.lean) bounds $M_1$ by $65/27$. After scalar subtraction the total is at most $20/27$, so the same raw pair has weight at least $9/20$ for every $1<\mu\le2$.

A second scalar subtraction sharpens the bound. For an even quartic $f$ the scalar coefficient is $(57 f(0)+34 f(1)-f(2))/90$. The amplified second residue at unit spacing is $f(x)=(3x^2+x^4)/2$. Its scalar $3/5$ contributes $3/40$ after the mass factor. Hence the remaining total is at most $65/27-5/3-3/40=719/1080$, and the very same marked point has weight at least $360/719>1/2$.

完整展开、有限和修正与替代路线见 [string](../work/string.md) 和 [telescoping](../work/telescoping.md)。这些资料中的附带端点论证不属于本题定理的依赖。

## 按用途选取最小入口

Use `lake build +ScalarHull.Name` for one module, replacing `Name` with the file stem below. Each entry brings in its own imports. The two audit files display the actual parameters of the principal statements.

| 所需结果 | 导入与依赖边界 |
| --- | --- |
| 给定一个可行测度，提取有符号矩和非负混合矩 | [Core](ScalarHull/Core.lean) 定义坐标。[Basic](ScalarHull/Basic.lean) 给出逐项积分转换。[BoundExpectation](ScalarHull/BoundExpectation.lean) 提供统一界的加法与比较，供 [Bound](ScalarHull/Bound.lean) 归纳使用。 |
| 由非负自旋权构造测度 | 从 [Atom](ScalarHull/Atom.lean) 的单层 `Spectrum` 出发。三质量取 [AtomThree](ScalarHull/AtomThree.lean)，可数层取 [AtomSeries](ScalarHull/AtomSeries.lean)。后者的余量条件和各阶可和性足以使用 [Tower](ScalarHull/Tower.lean)，不必采用具体的弦谱。 |
| 由偶幂展开给出全部偏波 | [GeometricSum](ScalarHull/GeometricSum.lean) 在非负双和中取一组对阶数独立的权。[Geometric](ScalarHull/Geometric.lean) 处理几何系数和可调重端。与 [Legendre](ScalarHull/Legendre.lean) 组合的入口是 [GeometricWave](ScalarHull/GeometricWave.lean)。 |
| 从形式级数恢复齐次不变量 | [Series](ScalarHull/Series.lean) 只固定变量和核。[PropagatorSym](ScalarHull/PropagatorSym.lean) 消去分母并验证对称性。[InvariantLimit](ScalarHull/InvariantLimit.lean) 对每一齐次次数取有限维闭像，无需极限级数在共同开域解析。 |
| 用具体留数验证有限修正的交叉 | [StringDef](ScalarHull/StringDef.lean) 定义层与修正因子。[StringPairDef](ScalarHull/StringPairDef.lean)、[StringPairAngle](ScalarHull/StringPairAngle.lean) 给出通道部分分式。[StringPairWeight](ScalarHull/StringPairWeight.lean) 证明交换两个层指标不改变权重。合成于 [StringPair](ScalarHull/StringPair.lean)。 |
| 由截断过渡到所有阶 | [Level](ScalarHull/Level.lean) 控制未修正系数。[StringWeightDef](ScalarHull/StringWeightDef.lean) 和 [StringWeight](ScalarHull/StringWeight.lean) 控制正实点上的修正及尾项。[PropagatorQuad](ScalarHull/PropagatorQuad.lean) 和 [TriangleApplyBound](ScalarHull/TriangleApplyBound.lean) 把修正带回二次不变量的传播子系数。[Triangle](ScalarHull/Triangle.lean) 的极限定理可单独复用。 |
| 证明权重与包含方向 | [StringWeightAll](ScalarHull/StringWeightAll.lean) 给出任意间距的严格总量界。[StringWeightOne](ScalarHull/StringWeightOne.lean) 的单位间距有理上界可独立编译。[Inclusion](ScalarHull/Inclusion.lean) 证明任意联合闭包标记点经缩放都留在系数体中，完全不使用正权见证。 |
