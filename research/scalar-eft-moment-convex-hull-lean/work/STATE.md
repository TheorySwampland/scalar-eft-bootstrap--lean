# 当前状态

目标为 [ENTRY.md](../ENTRY.md) 的精确否证。**原题与独立正权均已完成。** 原题的精确否证通过锁版 [Comparator](audit/comparator.json)，独立补充给出全范围正权、原始可行反例与严格包含。先看[验收范围](verification.md)、[双语证明索引](../output/Guide.md)与[恢复说明](../output/README.md)。下文按时间保留阶段记录，旧的待验项以末节为准。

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

## 核验准备

03:35 UTC。已将全部 28 个原稿文件逐一与 `79d253f` 的 Git 对象比对，一致。已运行[原数值证书](audit/manuscript.txt)，仅核对原稿式 (4) 的有理运算。主证明使用三质量族，不依赖这一计算。新编过的 `StringWeightAll` 证明一切正间距的严格前向总量界。

* [project.py](project.py) 核对输入、9 个 Lake 提交、许可与导入范围。[replay.py](replay.py) 已从独立源码副本启动锁版增量构建准备，每次取得分析队列后只增加至多两个项目模块。原始 Lean 检查和独立重建进同一单元锁。已协同错峰。
* 主干目录为 [output](../output/README.md)。[Guide](../output/Guide.md) 列出与原稿的对应及替代步骤。正式入口 [Solution](../output/Solution.lean) 和 [Supplement](../output/Supplement.lean) 的声明已写，尚待整链编译。不要将手稿、待编文件或中间审计当作整题结果。


## 合并文件核验

03:50 UTC。在已编依赖上合并 Exposure、Compact、Scale、Hull、Feasibility、Rational、Witness、Tower 和 Solution 的声明进行一次校验。[实际输出](audit/combined.txt)显示原题否证与三条关键引理只依赖标准三公理。这个校验覆盖了主证明的全部逻辑，尚未检查最终分文件的导入和附加正权分支。当前项目主路径新增 25 模块 3,451 行，另有正权等 22 模块 2,581 行，不含上游、原始输入或审计文件。

03:51 UTC 按 Owner 降优先指令停止未启动的旧排队项。已结束的独立重建仅包括锁定 Definition 和 Core，[记录](audit/rebuild.log)中的 5,391 个 Lake 作业包含共享缓存命中。其余重放暂停。后续只做交付所需的少量缺失模块和验收，每条实际命令使用共用的 research-task/.state/lock/lean.lock、nice 12 和单线程，保留单元内唯一队列。阶段计时均含排队，账号用量不归算本项。

正式分文件检查从 [check.py](check.py) 和 [accept.py](accept.py) 接续。后者分开运行审计、导出和原版 Comparator。导出仅取现有增量环境的 Solution，在独立源副本上由 Comparator 自行编译并导出原始 Challenge。macOS 上显式关闭沙箱。完成前不得将已编模块或合并核验记作 Comparator 验收。

## 正权分支接续

04:00 UTC。正权分支现有源码共 2,606 行，含单独入口。单位间距有限和给出未去标量总量不超过 65/27，故所拟的原始标记权下界为 9/20。其余间距使用严格的统一公式。独立声明中的归一化、同一原始标记对以及无条件反例，仍须经最终编译和公理审计。现已编过的底层估计不要视为这一整条分支的验收。

* 全套重放仍暂停。独立验收脚本按 v4.37.0-rc1 的 Lake 核对 26 个内核基础目标、4 个商类型声明、目标定理与三个允许公理。重建只需保留固定输入和版本化源码。启动验收前先检查 [增量说明](../output/README.md) 及当前队列要求。
* [三质量稿](three-mass.md) 已将极限步骤更新为实际的连续不等式与开覆盖证明。取整数归一化的 G、B 后，W 的负值及 B 的上界始终使用同一个正数 N。


## 补充声明

04:08 UTC。已补写同一凸组合测度的可行性、生成集经完整闭凸包后仍包含于系数体的证明以及严格包含的合成式。正权的单位间距分支另取第二层标量贡献 3/40，给出拟定的下界 360/719。主要与补充声明见[验收范围](verification.md)。这次新增的推导尚待编译。

当前主路径仍为 25 模块 3,451 行，补充共 23 模块 2,730 行。Exposure 分文件通过，Scale 在唯一队列等待。尚待验收的主模块为 Scale、Compact、Feasibility、Hull、Witness、Solution。补充模块为 Tower、TriangleApplyBound 的最后整理、TriangleApply、StringPair、Positive、Inclusion、Supplement。主声明和正权分别用 Audit 与 SupplementAudit 检查，不将后者计入 Comparator。

## 分文件条件定理

04:17 UTC。已实编 `ScalarHull.Witness` 的全部 52 个模块，包括 24 个本地模块、27 个原样 Tau Ceti 模块和锁版 Definition。最后两批依次为 Compact、Feasibility 和 Hull、Witness。直接目标 `counterexample_of_pos` 的唯一证明前提是阈值二的最优权为正。独立的反例及阈值权仍在另外的入口核验。已在[复用索引](../output/Guide.md)逐个链接 46 个 ScalarHull 模块。

[命令记录](audit/incremental.log)前四行是从单元根运行 `uv run --no-project work/check.py ScalarHull/Exposure.lean ScalarHull/Scale.lean` 的结果（03:52–04:10 UTC）。其后是带 UTC 时间的短增量记录，均含排队时间。整套独立重放没有继续。


## 主入口

04:19 UTC。Solution 和 Tower 两个入口都已实编，见[增量记录](audit/incremental.log)。主路径 53 个模块在独立项目内逐项编过，含本地 25 个模块、原版定义和原样 Tau Ceti。复核时每个对象都晚于自身及传递导入的本地源码。正在核对 45 条公理记录。补充尚缺最后 6 项分文件核验。完整源码重放仍暂停。


## 主审计

04:23 UTC。[Audit.txt](audit/Audit.txt) 确认原题否证、完整量词与所有 45 项传递公理检查。最终定理只依赖 propext、Classical.choice、Quot.sound。主证明源版本为 `4550d2f`，其 Solution 与核心证明自 `d4b88d5` 后未变。正在单独导出锁定声明的证明依赖，随后运行 Comparator。补充入口不作为比较目标。


## Comparator 原题验收

04:29:59 UTC。锁版 Comparator 对原题否证返回 accepted，默认 Lean 内核、陈述比较和公理检查通过。见[验收说明与限制](verification.md)、[原始判断](audit/comparator.json)、[主源码散列](audit/solution.sha256)、[导出记录](audit/export.json)和[操作记录](audit/acceptance.log)。本次使用受信的已编对象，解答单独导出，macOS 环境未启用沙箱。未运行整套重放或额外内核。

补充正在核验 TriangleApplyBound、TriangleApply，随后核验 StringPair、Positive、Inclusion、Supplement 和 SupplementAudit。Supplement 导入 Solution，Solution 的导入图不含补充分支。

## 独立正权与反向包含

04:36 UTC。有限修正的交换对称性、逐阶极限和标量扣除均已通过。Positive 初次合成有三处零阶化简失败，改为单列 scalar_zero 与 rows_zero。Positive 和 Inclusion 都在清除弃用名称后无告警复编通过。证明对每个有限阈值的严格下界 (μ+2)/(4μ+2)，并且同一个原始标记对在 1<μ≤2 时可达 9/20 以上。反向包含不需最优点存在。待核其余的 Supplement、SupplementAudit，尤其第二层再扣除 3/40 和严格包含的合成。主验收源文件与摘要复查无变化。


## 完成

2026-12-12 04:37:06 UTC。Supplement 编译和 [55 项补充审计](audit/SupplementAudit.txt)通过。结合[主审计](audit/Audit.txt)共有 100 个不同声明，逐个核对的传递公理都是 propext、Classical.choice、Quot.sound。原题否证单独由 Comparator 接受。正权在原始标记对上给出每个有限阈值的严格下界，以及阈值二的一份权重至少为 360/719 的见证。原始可行反例不属于完整闭凸包，另证该闭凸包严格包含于系数体。三质量族的参数含紧性选择，未形式化原稿中具体的二质量数值或附带的大间隙极限。

实际增量构建范围为全部 76 个项目模块。主线本地 25 个模块 3,451 行，补充本地 23 个模块 2,735 行。合计净新增 48 个证明模块 6,186 行。两个审计文件另计 188 行。上游 27 个文件 7,645 行和原题定义 104 行均不计入新增。版本化的[补充日志](audit/positive.log)保留实际纠错过程，最后一轮编译与两轮最终审计无警告。已比对联合清单、工具链和九项依赖，未启动全量重放。02:51–04:37 UTC 为墙上时间，含排队，未将共享额度消耗归给本项。

没有悬挂的编译或待办证明。恢复时按 [README](../output/README.md) 选取所需模块。直接核对已有交付可从单元根目录执行 `uv run --no-project work/project.py` 和 `uv run --no-project work/evidence.py --cached --supplement`。
