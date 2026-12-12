# 查重与复用

2026-12-12 UTC，先对照本机 [solved-core](https://github.com/ACACIA0047/research-discussion/blob/48635fc7a2c0ff234e3374008383b6339b62786a/zoo/lean/review/solved-core.md)、`zoo/lean/review/{statement,upstream}.md` 和 `zoo/lean/screen/{core,upstream}.md`，再核对版本、源码及公开近作。以下判断限于已查记录。

## 范围

* [Atlas #102](https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/problems/102-scalar-eft-moment-convex-hull.md)与[题面](../input/comparator/problem/0102-scalar-eft-moment-convex-hull/statement.md)研究完整形式矩空间。[Berman 等](https://arxiv.org/abs/2412.13368v1)是原始动机。[Berman–Riva](https://arxiv.org/abs/2612.07430v1)、[Huang 等](https://arxiv.org/abs/2612.07900v1)的谱条件与此处容许的同一质量上无限自旋有别。检索未找到与本题等价的完整外部解答。
* 复查 [OpenAI](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/formalization.yaml)、[Anthropic](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b)、[DeepMind](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819)的查重记录、公开检索和本机源码索引，未发现覆盖 `MomentHullConjecture` 的 Lean 证明。题录无法排除不同命名、未登记或未公开的结果。
* [Cheung–Hillman–Remmen](https://arxiv.org/abs/2408.03362v2)与 [Mansfield–Spradlin](https://arxiv.org/abs/2409.09561v2)支持原稿独立的正权见证。文献结论不作为 Lean 公理。参见[替代推导](string.md)。

## 入口

* [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c) 与目标同为 Lean 4.37.0-rc1，原 mathlib 为 `9a422c5b`，目标为 `31ce06ea`。取 `legP_mul_legP` 及所需传递依赖，保留 [Apache 2.0](../output/notice/TauCeti-LICENSE) 和各源码头。其 `shiftedLegendre` 在 $(1-z)/2$ 求值。正交与第二类函数和 #61 共查。
* [PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/OrthogonalPolynomials/LegendreBinomial.lean) 的二项式公式与四维阶乘式一致，原环境 Lean 4.36.0。乘积模块另需张量、Jacobi 等依赖。优先沿 TauCeti 与 mathlib 已有的同一多项式定义接入。
* [SecondKind](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Legendre/SecondKind.lean)为 Heine 积分。[lean-DLMF](https://github.com/bjbraams/lean-DLMF/tree/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre) 的整数阶 Neumann 积分和椭圆展开由 #61 跟进。本题可直接对角变量偶幂展开，避开第二类函数的支和归一化。
* [UniformIntegrable](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/MeasureTheory/Measure/FiniteMeasure/UniformIntegrable.lean)要求有限测度弱收敛及统一高阶界。[Milman](https://github.com/bjbraams/lean-LCS/blob/d2a9c3112132820d7d1bf2fbc340a9db3cd6213a/LocallyConvexSpaces/Milman.lean)可作用于闭凸包紧的情形。三质量路线改用非负混合矩坐标与面上的线性不等式，省去谱测度弱极限的唯一性与极点证明。

## 本地复用

用 e0c9948c 的 Git 归档递归解析 `TauCeti.RingTheory.Polynomial.ShiftedLegendre.Linearization` 的静态导入，原样保留 27 个 .lean 文件。无需 TauCeti 独立构建目录。锁定环境已逐个编过。#61 复用相同基础，另行处理实区间正交和第二类函数。这里继续以实数正系数与绝对可积性为目标。
