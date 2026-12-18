# 独立语义复核

复核范围为主证明作者编写的 T1、L10 与 T10 充分性、反向推出、速率恢复及有限窗。ScoreLower、ScoreLowerBranch、ScoreLowerOuter 是本复核人编写的必要性证明，另见 ScoreLower.md，须另人复核。ScoreLowerCheck 是本复核人补充的两项边界桥接。此处只记录声明、定义及证明的数学对应性，运行环境与递归公理交由统一验收。

## T1

核对 substitution.tex 246–319，Basic、Loss、Decision、Dual、Operational、Unrestricted。

* Sim 的同一个有限种子律、编码器族和解码器族在所有输入和输出之前存在。loss_game 在每个固定目标上给同一个模拟核满足最坏行和事件的界，展示达到并且对任意可行核成立。worst_eq 转换到 common 的逐点最小质量，loss 正是 1 减 overlap。unit price 的 unrestricted 还用 IsLeast 明写最坏 TV 最小值。
* H 优化全部确定性编码和解码对。through 覆盖共享随机模拟，H_attain 实现上界。每个任务分别评估 A 和 B，各有自己的编码、解码。Task.matrix 等于先验乘以取值在闭区间的收益。joint 直接取联合概率，编码器只看 X。N 是行最大值之和，对应猜测者完全知道 X 时的正确率。prior_pos 覆盖每个联合律，排除分母为零。guessGap 先对差额取正部，再除 N。
* restricted 的枚举是所有确定性 d 从 Z 到任意指定有限非空 V。取 V 为 Fin k 得原式，不要求 d 满射。每个 d 重新进入 loss 优化，允许依赖 d。operational 量化所有有限非空 X 和 U，约束只有答案数不超过 V 的基数，然后分别给出 S 与 V 上的收益见证、联合律见证。at_peak 保障分组最大值可达。restrict_full 处理 k 至少等于输出数。unit_price 不取正部且提供零差额常值见证，unrestricted 在无基数限制下给出完整两类极值。
* 判定为数学语义一致。按类型非空正对应论文有正整数个符号的信道和决策。没有发现将逐任务模拟误当作统一模拟的情况。

## L10

核对 capacity.tex 145–183，ScaleWindow、RankHide、ScoreLaw、ScoreGuess、ScoreMoment。

* mass 是任意有限信道各消息数最优成功率构成的尾差，law_total、has_tail 证明总质量和尾事件。mean 在该离散律上取实级数。X 使用 min k (n^2) 后再做 z 压缩，b 作用于原整数 k 的截断减法，未把不同编码器绑在一起。
* Shape 只在闭单位区间要求连续和保序，端点条件给出值域。Block 使用零起始下标 i，实际层为 i+1，恰有 2^(i+1) 个标签。prior 恰为增量除以此数和终点函数值。S 使用一张对角收益矩阵，只有层和标签都对才得分，解码器只有信道输出。denom_pos 排除无限多个异常长度。n 从 1 开始符合原文，零下标值只补成全函数。
* scaled 和 hidden_value 连接真实猜测优化。RankHide 用独立均匀选择等大块、只计无干扰情形的下界，和正文任选子集的论证方式有别，所得两侧误差保留 N−1 及 f(z_N) 因子。omegaF 覆盖整个闭区间且只限制距离，omega_le 证明相应上界。score_transfer 双侧原式成立。主定义在零分母时选均匀律，本次补充 any_fallback 以任意实数替代其成功率，故允许任意先验。
* 判定为数学语义一致，未发现静默移除零分母长度或隐藏层由解码器事先看见的情形。

## T10

核对 capacity.tex 206–237、249–251，Concentration、ScoreTransform、ScoreVariance、ScoreLimits、ScoreMoment、ScoreWindow。

* two_scores 的信道序列是任意随 n 变化的有限非空字母表。R 是非负实数。FirstEquiv 与 ref 使用两个方向各自的辅助标签序列和消失误差，参考比特数向下取整。结论是第一实际猜测率趋于 a，第二实际猜测率减第一实际率平方趋于零。第二差额没有被认作有限长度的精确方差。
* first_concentrate、transform、two_moments 和 mean_iff 连通原始序列、一阶集中、截断压缩和真实猜测分数，两方向齐备。recover 与 unknown 处理 a 小于 1 的逆变换。本次补充 unknown_detector 显式量化未知率存在性，并从实际第一分数的极限推出非负。a 等于 1 未误作为有限率。first_zero 用单分数处理 R 等于零。
* score_window 证明两侧有限界，k 为零时 distWindow 不减一取负下标，额外误差只给二次矩上侧。shift 为以 2 为底对数三倍上取整。主作者的上述部分判定为数学语义一致。必要性独立核对请另行交叉安排。

## L10 原文的均匀保留构造

按 capacity.tex 167–181 复核 Retained、RetainedFirst、RetainedCode，并回查 ScaleSubsets、ScaleCodes、RankHide。上述新增证明在 Info.Scale.Retained 内，逐层从所有等大小子集均匀抽取，补足了前次复核所记的构造差异。

* Sub k b 为 2^(k+b) 个消息中包含 2^k 项的子集。lottery 在不同层取独立乘积，independent 按任一组测试函数证明乘法。acceptance 对任一固定消息给出精确保留概率 2^(-b)，ok_avg 与 clash 对任意各层原始译码结果列给出单层和异层两两命中概率。该量词可以先固定每个输出再代入各层确定译码器。发送当前层只依赖当前层保留集，早先层的保留集不会参与其输出分布。
* before_interference 将保留下来的正确消息按原始信道概率求和并除 2^k，平均后等于整个 2^(k+b) 消息码的 hit。relabel 为各保留子集与局部标签集的双射。code 先对真实的层与局部标签应用逆标号，再按对应层原编码器发送。decode 逐层找最早命中的保留回答并给出正向标号。无任何命中时可输出一个固定标签，lower_point 只用到其收益非负。解码无真实层输入。
* before 是用当前命中指示减去与其他 N−1 层同时命中的指示和，包括晚于当前的层。它是保守下界。bound_win 把它和真实最早命中事件逐项比较，mean_before 恰为 2^(-b)(1−(N−1)2^(-b))。lower_point 与 construction 把每个输出上的加权下界相加，得到原稿所需常数。即使 N−1 大于 2^b，下界为负也依然合法。
* construction 对所有非负层权重使用 pm_best 同时选出每层的最优大码。先对独立均匀保留方案取平均，再选一个确定方案使其加权成功值不低于平均，最后比较允许所有编码和单次译码器的 hidden。代入原文增量权重后，各层成功率至多一，故乘性损失不超过 f(z_N)(N−1)2^(-b)。N=1 时无碰撞项。原稿 N=n² 且 n≥1，所需非空层前提成立。判定数学语义一致。

## 测量部分展示式终审

再次逐项比对 M029–M066 与相邻断言。新增 AggFinest 给出 M064 条件幂和比和其后绝对阶数倒数系数的精确界。AggDisplay 给出实际调度的有符号因子及 M065 乘积秩本身的成本等式。AggDisplayed 补足显式前缀费用和双代价代表式。AggAlloc 统一所有非零阶的块优化与保序，特别包括可能无最大值的低阶情形。AggOrderLimit 对准全体阶数一致逼近与后验支持最大值。AggLayered 在原文引用的 [Li 原文定义 1 式 (6)](https://arxiv.org/pdf/2501.13736v4#page=5) 上截取有限支撑，独立证明均匀两点与已知任务给出两种有限增量不等的实例。外部文献的上确界定理属于背景，未作为 Lean 证明依赖。

