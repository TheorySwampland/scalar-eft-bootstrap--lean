# Atlas #102 的验收范围

[原题](../input/comparator/problem/0102-scalar-eft-moment-convex-hull/statement.md) · [锁定定义](../output/ResearchAtlas/Atlas0102ScalarEftMomentConvexHull/Definition.lean) · [证明索引](../output/Guide.md) · [当前核验状态](STATE.md)

## 原题声明

[Solution](../output/Solution.lean) 在原命名空间内声明

```lean
ResearchAtlas.Atlas0102ScalarEftMomentConvexHull.Refutation.not_scalar_moment_hull_exhaustion :
  ¬ ResearchAtlas.Atlas0102ScalarEftMomentConvexHull.MomentHullConjecture
```

没有显式或隐式参数、类型类参数或外部假设。下文短名在打开 `ResearchAtlas.Atlas0102ScalarEftMomentConvexHull` 和 `MeasureTheory` 后使用。展开 `MomentHullConjecture` 后，否定号下的完整命题是

```lean
(∀ μ : ℝ, 1 < μ → 0 < optimalWeight μ) ∧
coefficientBody = closure (convexHull ℝ
  {g | ∃ μ : ℝ, 1 < μ ∧ ∃ factor : ℝ, 1 ≤ factor ∧
    ∃ e ∈ limitingMaximizers μ, g = scaleMass factor e})
```

* `Coefficients` 是全体满足 $2m+3n\ge2$ 的非负整数指标上的实函数，带乘积拓扑。系数的线性关系由原定义逐项计算。
* `SpectralPoint` 是 `ℕ × Set.Ici (1 : ℝ)`，第一个分量 $i$ 编码自旋 $2(i+1)$。对给定系数向量 $g$，同一正 Borel 测度 $p$ 的总量为一，且 $g_{1,0}=1$。对每个 $k\ge2$ 和 $0\le q\le k-2$，`Feasible g p` 同时要求 `Integrable (moment k q) p` 与完整积分等式。系数体是这些原始可行向量的闭包。
* `thresholdSet μ` 中的概率测度为孤立的单位质量平方自旋二原子加同一个余量。标记权 $b\in[0,1]$，余量在 $y<\mu$ 上为零。最优权取自原始标记对的实权上确界。`limitingMaximizers μ` 要求 $(g,b)$ 在这些对的联合闭包里，且 $b=\beta_\mu$。
* `ScalarHull.generators` 抄录等号右侧的集合。`ScalarHull.completedHull` 按原顺序取凸包再取闭包。Lean 以定义相等直接使用它们。没有添加生成元的存在性、极值可达性、谱的有限性或额外的拓扑假设。

## 条件与独立结论

[Witness](../output/ScalarHull/Witness.lean) 的可复用结果有一个显式前提。

```lean
ScalarHull.counterexample_of_pos (hb : 0 < optimalWeight 2) :
  ∃ (g : Coefficients) (p : Measure SpectralPoint), Feasible g p ∧ g ∉ completedHull
```

反设原命题后，第一款在 $\mu=2$ 时就是这个前提。第二款与上式矛盾。因此原题的否证不依赖单独的正权证明。

[Positive](../output/ScalarHull/Positive.lean) 和 [Supplement](../output/Supplement.lean) 将以下声明分开，各自的参数如下。命名空间为 `ScalarHull`。验证情况以本页末节及实际审计输出为准。

```lean
optimalWeight_lower (μ : ℝ) (hμ : 1 < μ) :
  (μ + 2) / (4 * μ + 2) < optimalWeight μ
optimalWeight_pos (μ : ℝ) (hμ : 1 < μ) : 0 < optimalWeight μ
optimalWeight_gt_quarter (μ : ℝ) (hμ : 1 < μ) : 1/4 < optimalWeight μ
optimalWeight_gt_two_fifths (μ : ℝ) (hμ : 1 < μ) (hu : μ ≤ 2) :
  2/5 < optimalWeight μ
VS.raw_threshold_two_refined :
  ∃ z ∈ thresholdSet 2, 360/719 ≤ (z.2 : ℝ)
optimalWeight_gt_half (μ : ℝ) (hu : μ ≤ 2) : 1/2 < optimalWeight μ
counterexample :
  ∃ (g : Coefficients) (p : Measure SpectralPoint), Feasible g p ∧ g ∉ completedHull
exhaustion_fails : coefficientBody ≠ completedHull
completedHull_strict : completedHull ⊂ coefficientBody
```

其中 $\mu\le2$ 时的下界由同一原始标记对给出。原题的物理范围为 $1<\mu\le2$。三质量证明没有断言原稿式 (4) 中特定的二质量系数向量就是这里的反例。对正权也没有断言达到上确界、大间隙极限或最优向量收敛。

## 核验记录

锁定输入来自 `research-atlas-comparator@72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b`。[project.py](project.py) 对照定义、原始 Refutation、输入清单、九个 Lake 包的版本与许可，以及上游文件散列。复现方式见 [README](../output/README.md)。

2026-12-12 04:19 UTC 主入口编译成功。04:23 UTC 从最终独立模块导入 Solution 的[审计文件](../output/Audit.lean)无警告通过。[原始输出](audit/Audit.txt)第 1–16 行给出实际类型、证明和公理，第 17–58 行给出谱、各阶可行性、联合闭包和完整生成集，第 80–89 行给出分离定理的前提与结论。45 项公理检查均只使用标准集合。最终定理实际使用 `propext`、`Classical.choice`、`Quot.sound`。两个 Tau Ceti 入口的传递公理也是这三项。

### Comparator

2026-12-12 04:29:59 UTC，[原始 JSON](audit/comparator.json)的判断为 **accepted**。只比较一个目标，即上面的原题否证。[命令与时间](audit/acceptance.log)涵盖审计、解答导出和比较三项。耗时包括资源排队。

| 检查 | 实际结果 |
| --- | --- |
| 源码和依赖 | [主源码清单](audit/solution.sha256)含 53 个模块及 5 项核验输入。原始定义及挑战与锁定 Git 对象一致。 |
| 解答构建 | 本单元用锁版 Lean 单线程增量编译。没有全量重放 mathlib 或全部本地模块。 |
| 解答导出 | [工具链标识](audit/export-header.json)给出 Lean 4.37.0-rc1，Git `0b77e12952ad39077d80d8bd6b66d601f225c321`，lean4export 3.1.0。[导出记录](audit/export.json)含命令、源码散列以及 272,352,303 字节导出文件的 SHA-256。 |
| 挑战构建和导出 | Comparator 在独立源码副本上自行完成，均为 `success`。唯一的占位告警来自原始挑战模板。该模块没有被 Solution 或 Supplement 导入。 |
| 陈述、公理、内核 | `compare_statements`、`check_axioms`、`Lean default` 均为 `success`。没有运行可选外部内核。 |

本机为 macOS。命令用 `--solution-from-export` 读取单独导出的解答，故报告中 Comparator 自己的 `build_solution` 和 `export_solution` 均为 `skipped`。显式使用 `--inadvisably-no-sandbox`，报告为 `sandboxed: false`。此次结果依赖受信任的本机工具链、源码和缓存，未做隔离环境下的从零重建。导出文件留在可再生缓存内，版本库保存其来源和摘要。在单元根目录运行 `uv run --no-project work/evidence.py --cached` 可核对归档记录与当前源码。这一脚本不运行内核。重新验证证明的命令见 [README](../output/README.md)。

**Verification scope.** The pinned comparator accepted the exact negation with its default kernel. It built and exported the original challenge and checked the separately exported solution. The local run used a trusted incremental cache without sandboxing. The independent results on the two clauses are outside this comparator target.

### 独立分支

正权、原始反例和严格包含的最后核验正在进行。
