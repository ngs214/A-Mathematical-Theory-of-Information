# 预测、两分数与速率端点复核

逐项对照 paper/sections 下的原文、review/links.txt 和声明中的定义。单独导入 Information.ScaleDetails、Information.ScoreWindow、Information.Prediction、Information.ScoreLower，对这四项的所有链接声明执行了 Lean #check。C8 的初次证明也由本复核者完成，这部分属于重读原文后的自查。下列名称均相对 Info.Scale，除特别说明外。

## C7 与附录中的两个误差公式

原文为 capacity.tex 第 117–136 行，app_limits.tex 第 4–37 行。核对 Profiles、Budget、BudgetUpper、BudgetLower、Prediction。

- Test 包含任意有限状态集和非空有限行动集。Info.MatrixTest 对实收益只加逐项非负和 N ≤ 1。Prediction.Family 逐块给任意非空的题集，允许无限多题和变化字母表。eval 使用信道的最优决策值。L 使用有 2^k 个标号的无噪声信道，m 取自然数下整，减法自动截到零。R = 0 和 η > R 都有定义。
- original_budget 左侧先固定整条一阶等价的流，再令逐块题上确界趋零。右侧依次对题取上确界、对块长取上极限、对正扰动取右极限。band 对每个固定正扰动和正误差，最终同时对所有题成立。fill 把严格递增子序列上的端点选取补成同一条等价信道流，保留了左侧按流量化的顺序。
- D_limit 给出真实右极限。spread、high 经证在 [0,1] 内，题集也非空，故这里的实数上确界和上极限有效。D false 计算两侧较大的偏差，D true 计算半宽，width_limit 又给出完整宽度的极限为 2 倍 D true。
- 速率固定后 predictor 可以任意依赖 n 和题目，输入不包含信道。E 先对各题的绝对误差取上确界，再取块长上极限，最后对整条符合条件的流取上确界。用 EReal 可以保留无界预测带来的正无穷。budget_prediction 给出原预算误差与所有预测器误差的下确界，后者正好是半宽。没有要求某个预测器取到下确界。

## T10 的必要性及边界

原文为 capacity.tex 第 145–158、206–251 行。核对 ScoreLaw、ScoreGuess、ScoreWindow、ScoreLowerBranch、ScoreLowerOuter、ScoreLower。

- Score.one_insufficient 在任意指定实数 r > 0 后，量化任意随 n 变化的有限状态、非空有限行动和全体实收益矩阵。无须正性、范数界或跨块统一界。构造出的同一条流在每一块的最优值都与 ref r 相等，同时对所有实数 s ≥ 0 排除与 ref s 的一阶等价。逐块完全同分足以排除任何只依据这条分数序列的判别。
- alternate 在奇数块完全使用 ref r，偶数块在 ref 0 和 ref (2*r) 间作可见随机选择。blend_exists 与 random_value 处理端点同分及负收益。odd_force 只用奇数子序列迫使 s = r。outer_lower 最终对所有混合权重给出开区间 (r/2,3r/2) 外概率的同一下界，该下界趋一。outer_limit 沿偶数子序列与可逆性要求的概率趋零矛盾。
- 正率条件与 first_zero 相容。Score.prior 按层索引 k−1 储存先验并在分母为零时取均匀分布，denom_pos 保证只有有限例外。S 的对角收益要求一次猜中两个下标。two_scores 使用第二分数减去第一分数的平方，moments、eps_limit 与 score_window 给出了真实矩及其有限误差关系。unknown 和 recover 只在极限小于 1 时还原有限率。

## T11 的两端极限和任意偏移集合

原文为 capacity.tex 第 257–281、303–313、332–382 行。核对 Rates、Moments、Ends、Criterion 及近优编码器的定义。

- Gamma 对所有从 M = 2^⌈nK⌉ 个消息到信道输入的函数取最大，无单射要求。codeLaw 是均匀消息与真实输出的联合律。objective 在 t = 0 时取 Z 的均值，其余偏移是指数矩的二进对数除以带符号的 t，故负偏移确实对应最小矩。Gamma_max 允许每块、每偏移分别选择映射。
- Ctx、Csim 是 EReal，非负而允许正无穷。clip_spec 对正 K 及非负 c 证明转回扩展实数后精确等于 min(K,c)，含 c = +∞ 时的 K。lower_end 对 −t 先取块长下极限，upper_end 对 t 先取块长上极限，两者随后才取实变量 t 趋正无穷的极限。Gamma_range 及 Kround_limit 保证块长端的实上下极限有界。无需假设整条块长序列收敛。
- criterion 中 T 是任意无上界的正实数集合，明确要求每个实数之上都有 T 的元素。Tests 与 Orders 对每个固定元素逐一收敛。tests_iff_orders 仅在最终 n > t 且 n > 0 时使用换阶界，有限前缀的全函数补值不影响断言。由 R < K 可消去端点截断。允许 R = 0。
- 近优结论量化每一个被测偏移和每一条编码器序列。nearOptimal 的差趋零在原目标值上度量，codeConcentrates 对每个 ε > 0 令实际编码联合律上 |Z−R| ≥ ε 的概率趋零。辅助引理 encoder_concentration 用到的 Csim = R 在主定理中由 sim_of_tests 推出，未附加给调用者。

## C8 的任意速率序列和模拟方向

原文为 capacity.tex 第 455–467 行。核对 ScaleShannon、ScaleMemoryless、ScaleCodes、Rates、RateCuts、Unrestricted、Loss。

- iid 以单标号无噪声信道为零次乘积，后继按独立条件分布相乘。capacity_max 给出全体输入律的互信息最大值及其可达性。iid_first 在证明内部选择大于容量和输入字母数对数的 K，结论本身面向每个有限信道。shannon 证明两个扩展实数速率都等于这个有限最大值。
- 消息数 m 为任意正整数序列。Below 使用 log₂(m n)/n 的扩展实数上极限严格小于容量，Above 使用扩展实数下极限严格大于容量。允许振荡、无界及下极限为正无穷。没有要求速率收敛，也不对等号处强作预测。n = 0 的补值对所有这些极限均无影响。
- good_codes 给出低于容量时的一列实际编码器和译码器，均匀消息平均错误率趋零。高于容量时 shannon 给出最优平均成功率 pm 趋零，strict_code 量化任意一列编码与译码。pm_best 给出逐块最优界，随机混合也不能提高上界。
- simErr 的方向是用有 m 个标号的无噪声信道模拟目标信道。loss_game 与 worst_tv 把损失解释为共享随机模拟的最小最坏输入总变差。高于容量时 simulate 给出损失趋零，低于容量时 sim_fail 给出损失趋一。容量为零时低侧条件为空，高侧仍有效。

## 结论

上述四项的链接声明未发现量词、误差方向、极限顺序或正无穷处理方面的缺口。曾在 app_limits 第 1–22 行的索引概述中见到外层上确界与上极限的文字次序倒置，已单独通知整合者。Lean 定义 Prediction.E 的次序与原文一致。
