# 正部残差分离论证复核

本次补证对应 substitution.tex 第 334–337、345–378 和 399–406 行。文件依次为 Information.ScaleResidual、Information.ScaleRegion、Information.ScaleSeparation 和 Information.ScaleGuessMax，名称均在 Info.Scale.Shortfall 下。复核使用投稿包中相同的原稿。原已证的有限博弈路线保留。

## 极值的对象

- 固定目标输入 S 及回答集 U。原文已有将任意题压到这两个字母表的步骤。本次 compact_max 对 S × U 上的整个概率单纯形取最大，compact_decision 对先验单纯形与 [0,1] 收益矩阵的乘积取最大。H_cont、N_cont、raw_continuous 直接检查目标连续性，joint_floor 给出分母至少 1/|U|。这里的极值包括有零质量的条目。
- 第 348–351 行 M018。entries 将实际信道摊成 S × U 上的实函数。region 使用两个可实现信道矩阵集的线性组合。direct_sim 用随机表使任意直接信道 D 均可实现，region_iff 将成员条件还原为同一个共享方案 C 与任意 D 的 tC+εD。loss_iff 和原有 Info.dominate_iff 一起给出元素逐项支配与损失不超过 ε 的等价，包含 ε = 0。geometry 和 region_min 单独给出非空性、紧性、凸性和最小值取得。

## 方向导数及分离证据

- 第 355–360 行。residual 逐项取 max(W−Q,0)，cost 取其平方和。square_deriv 在零点直接求差商，其值为自变量的正部，极限为零。path_deriv 为实参数路径 Q+u(Q′−Q) 在零处的 HasDerivAt，导数为 −2⟨F,Q′−Q⟩。derivative_nonnegative 只用路径右侧的可行性和最小性证明非负，允许 Q 处在边界上。
- 第 361–367 行 M019。joint_witness 严格使用 W = Bd 的具体矩阵，P 是该最小点残差除以其总和的联合律。support_max 对整个可行域给出最大配对为 tH_A(P)+εN(P)，normalized_supporting 证明在同一最小点取得此最大值。Info.direct 使 N(P) 正是直接观察成功率。最后一项由实际解码器 d 能取得 Bd 的配对推出上界 H_B(P)。
- 第 370–373 行 M020。在同一条 joint_witness 中证明 ⟨P,W−Q⟩ = (∑ F²)/(∑ F) > 0，进而证明 ε < guessGap t A B P。该推论对任意非负 ε 成立，只在除法之前按残差是否非零分支。
- 第 374–378 行。vanishing 对任意猜测损失上界及任意可行最小点排除非零残差。residual_route 先从紧性取得实际最大化联合律及其分数 ε，再逐个量化 d 和相应的最小点 Q，得出零残差、支配及受限损失等于 ε。group_loss、group_injective 和 constant_target 分别处理分组、单射及任意先验下的常值答案。
- 第 399–406 行。finite_duality 独立证明逐项支配和对所有非负收益矩阵的线性界等价，反向证据 separating_matrix 直接使用未归一的正部残差。

## 依赖与验证

分离路线本身不调用 Info.operational 或 Info.guess_witness。与既有工程衔接时，损失最小值及逐个模拟的损失上界仍使用 Info.loss_game，已证的直接方向使用 Info.guess_upper。这些先行引理的证明含有限博弈，不影响新增方向导数与分离证据的独立构造。四文件均通过逐文件 Lean 编译。对新增索引涉及的 35 个不同声明逐一执行了 #print axioms，输出仅含 propext、Classical.choice、Quot.sound。完整关键类型与依赖打印记录在 logs/ScaleResidualAudit.log。
