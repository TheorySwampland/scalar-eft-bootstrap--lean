# 当前状态

目标为 [ENTRY.md](../ENTRY.md) 的精确否证。当前没有整题核验结论。

## 2026-12-12 UTC

* 02:51–03:00　已核对锁定声明、原稿、[上游资料](upstream.md)与缓存。按本仓 alpha 工作流建立独立单元。已用共享缓存单线程编译原版 Definition 和 ScalarHull.Core。独立项目不依赖其它题面。查重与原样上游代码不计净新增。未运行 Comparator。
* 主路线以三个质量平方的有理振幅代替原稿需要定量正权的二质量极点。反设整题可直接使用正权分句，仍需在一个测度上证明全阶等式并排除完整闭凸包。另行实现[正权见证](string.md)。具体证明和可复用范围随构建记录更新。
* 增量核验从本单元运行 `nice -n 10 uv run work/check.py ScalarHull/Core.lean`。参数相对 output。脚本通过文件锁让所有参与者共用单个 Lean 进程名额。缓存目录与可再生输出不承担持久记录职责。

## 首批引理

03:09 UTC 前已在锁定环境编译 Core、Basic、Crossing、Face、Series 与 Geometric。前四个模块共 633 行。见[完整类型与公理](audit/Face.txt)和[核验文件](audit/Face.lean)。三质量符号检验 `test_nonneg` 的输入仍含三个质量的角矩表示、交叉对称、轻端为零和重端非负。[推导](three-mass.md)解释怎样由原题的闭包约束获得这些输入。独立的[二质量备选](two-mass-test.md)有额外的正权下界条件。

已原样增量编译 TauCeti 的 Legendre 乘积模块与传递依赖，共 27 文件 7,645 行，未计入本地新增。与 #61 共用这批结果，正交与第二类函数由该端处理。03:09 UTC 按协调端要求将本机 analysis.lock 纳入统一队列。已启动任务自然结束。共享额度以协调端记录为准。

## 第二批引理

03:26 UTC 时已有 28 个本地模块逐项编过，当前源码合计 3,912 行。含上游接口、本地推导与独立正权分支，不含原版 Definition 与 TauCeti。个别文件已按 linter 调整，最终以 Lake 整体验证为准。

* [Bound](../output/ScalarHull/Bound.lean) 在同一可行测度上给出 B1 的精确等式、64 和 8 的界，以及任意阶 wave 幂的一致界。已核传递公理为标准三项。
* [Atom](../output/ScalarHull/Atom.lean)、[AtomThree](../output/ScalarHull/AtomThree.lean)、[AtomSeries](../output/ScalarHull/AtomSeries.lean) 将非负自旋行接入一个测度。[Legendre](../output/ScalarHull/Legendre.lean) 已编并向正权和反例两端提供角展开。
* [Invariant](../output/ScalarHull/Invariant.lean)、[InvariantLimit](../output/ScalarHull/InvariantLimit.lean) 已编，实现形式交叉级数和逐阶极限到题面系数的转换。实测该组声明仅依赖标准三公理。[Interpolation](../output/ScalarHull/Interpolation.lean) 已把三质量递推接到符号检验。
* [正权推导](string.md) 采用对称双留数矩阵与离散 Gram 递推。独立的[矩形求和路线](telescoping.md)只保留为数学资料。已编 Gram、Level、Correction、StringWeight 等模块，尚需核验有限插值、极限合成及归一化。
* 所有待连接的入口保存在 output。主证明接续点为 Exposure、Compact、Scale、Hull、Feasibility、Witness，再到 Solution。当前等待共享队列的合并校调，尚未运行整题与 Comparator。以本单元文件锁串行排进 analysis.lock。
