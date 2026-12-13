# Lean 形式化

## 任务

### 形式化目标

在 [Comparator 固定版](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0102ScalarEftMomentConvexHull) 上证明 Atlas #102 的 [Refutation](input/comparator/lean/ResearchAtlas/Atlas0102ScalarEftMomentConvexHull/Refutation/Challenge.lean)，即 `ResearchAtlas.Atlas0102ScalarEftMomentConvexHull.Refutation.not_scalar_moment_hull_exhaustion : ¬ MomentHullConjecture`。保留[完整定义](input/comparator/lean/ResearchAtlas/Atlas0102ScalarEftMomentConvexHull/Definition.lean)，要求一个概率测度满足全部阶的绝对可积性与矩方程。原始带标记对先取权重上确界，再在联合闭包内取最优截面。穷尽等式含所有阈值、全部有限缩放和有限凸组合的系数逐点闭包。

[原稿](input/manuscript/output/result.md)的正阈值权结论按实际证明范围单列。全题不增加假设或公理，不导入带占位的 Challenge。独立列出条件引理与可复用模块。交付前核对完整类型与传递公理，适用时在锁定环境运行 Comparator。

### 已有材料

[输入与版本](input/README.md)、[当前状态](work/STATE.md)、[验收结果与范围](work/verification.md)、[上游查重](work/upstream.md)及[项目说明](output/README.md)。接续前先读当前状态。

### 资源和权限

* 资源：工作目录限本单元。可只读使用原稿、题面仓库、研究评估、公开源码索引与共享依赖。
* 权限：可检索文献与软件，上游复用须附来源和许可。分批仅提交本目录，保留其它改动和原有同步机制，不推送、不对外发布、不删除远端。
* 工具与预算：共享 Apple M2（8 核，24 GiB），可用 Lean、Lake、elan、Python 等。Ising 优先。用已有 mathlib 缓存与 Lake overrides，主端与子代理合用一条单线程增量编译队列，大型全编事先协调。遵循 Owner 对账号额度与协作的指示。

## 证明推进

围绕目标定理补齐关键缺口，复用适用的证明和库。开始大型实现前，先查找已有的形式化结果，核对其实际声明和假设。日常采用增量构建、复用编译结果；额外检查围绕具体问题展开，解决后继续推进证明。

将未完成的 Lean 草稿、辅助程序和必要数据保存在持久的 `draft/` 中，暂时不能构建的源码也要保留。有复用价值的补充证明和备选路线也可保留。在 `work/STATE.md` 中记录当前进展、剩余条件和材料用途，方便后续接续工作。目标或工作方式发生变化时，同步修订对应说明。

## 交付

正式项目放在 `output/`，交付前确认构建通过。项目应有清楚的架构，并随附必要源码、修改过的第三方代码、工具链和依赖的版本及恢复说明，使其能够独立构建和分发。参考原文与采用版本保存在 `input/`。

将最终定理的实际完整 Lean 类型整理成便于 Owner 阅读的形式，保留全部参数和假设，包括隐式参数与类型类参数。说明自定义概念和额外假设，并列明实际公理依赖。Owner 核对陈述是否表达了原题，Lean 检查证明的正确性。

## 旧路径

查重快照 `work/audit/screen.tsv` 保留当时的路径与散列，不随路径迁移改写；其中 research-discussion 的 `zoo/lean/` 已撤销，现为 research-task 的 `task/research-swarm/lean/`。记录中的全机锁（`ising.lock`、`analysis.lock`、`proof.lock`）是 2026-12-12 的临时安排，已撤销，编译与核验不再加全机锁。
