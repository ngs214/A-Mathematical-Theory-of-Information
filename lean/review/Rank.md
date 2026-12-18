# 排名与猜测支线核对

按本次哈希核验后的 sections/measurement.tex 与 sections/app_measurement.tex，命名空间均为 Info.Rank。类型及递归公理另由统一审计导出。源模块与同名 logs/Rank*.log 一一对应，日志为空表示 Lean 无诊断，须结合构建退出码。

## 语义与编译

- D3（measurement 58–85）。Rank.lean 的 Sorted.ord 是正支撑与 Fin (card I) 的双射，sorted 要求非增概率，idx 对存储下标加一。sort 由 Tuple.sort 实现。RankCost.lean 的 rank_min 应用 mathlib 的 Antivary.sum_mul_le_sum_mul_comp_perm，rank_eq 消除并列次序，moment_min 用乘 r 的秩矩统一两种方向，log_min 处理零阶。C、condCost、increment、increments、U 取条件后验族 A 和观察概率 P，在矩上先按 P 平均再取 logb 2，任意独立有限辅助 b 在所有 y 共用，乘积分布在每个 y 重新排序。sSup 取所有有限支撑辅助的增量集。RankAtoms.restrictLaw（全名 Info.Rank.restrictLaw）和 support_sum 从一般 Info.Law 消除零项，RankLaw.lean 的 obs、post、disintegrate 对真实观测任意函数分解。RankAtoms.lean 的 prob_eq 给出每个实现上的后验等于联合原子概率除观测概率。
- L3（measurement 515–532）。Rank.lean 的 schedule 用逐行已经出现的项的数目及其最大下标证明秩上界，RankLog.lean 的 schedule_lower 证明下界。RankPower.lean 的 power_priority_iff 将调度顺序双向对应到真实乘积概率。moment_ratio 直接算出附录中的矩比与缺陷幂均值，RankTangent.lean 的 signed_mean 由实数幂切线证明两侧。RankHarmonic.lean 的 harmonic_aux 和 RankSingle.lean 的 harmonic_rank 已编译，分别给出全部实数 r > -1（包括零）和任意 N≥1、无辅助两组不等式，d 可以为任意条件支撑上界。此处 M 是其最小选择。等号刻画、M,N>1 的严格性单独追踪。
- T4（measurement 649–661）。RankLaw.lean 允许任意有限正支撑 Ω，X、W、V 是任意函数。RankAtoms.lean 给出从含零有限样本的支撑桥。RankDensity.lean 中 Orders 量化每个观测值的所有合法并列处理，orders 构造实例，priority_iff 表明这些恰为真实条件乘积概率排序。defect_moment、D_moment 以实际双射的倒数和求条件及总体矩。err = saving - density，err_eq 使用同一 (ω,j) 抵消 j。paired_ranks 给出完整两段界，paired_Lr 甚至允许两个未知量不同，按 n+1 遍历所有正整数截止值，证明实数 r≥1 的绝对 r 阶矩趋零。零值及零观察均由支撑去除。该项已实编。独立核对见 CrossRates.md。
- C2（measurement 692–711）。RankChain.lean 中 pref x k 按从新到旧存储前 k 项，0 为 []。任意有限元组可取其前 k 个坐标，坐标字母表可并入共同有限并集，末项以后的值不参与。chain_prob 由原子条件概率取商，chain_entropy 给出熵链式恒等式。R_zero 在 RankLog.lean 证明空前缀的秩为 idx j，telescope 在同一辅助上求和消去所有中间项，chain_finite 的 d 只控制最后一个前缀的条件支撑。chain_L1、chain_Lr 对每个 i 证明实际对数秩增量的收敛。已实编。独立核对见 Integration.md。

- T3（measurement 536–550）。RankSup.lean 的 schedule_mean 由排序最优性和 relabel 转换任意 J，得到任意有限独立辅助的界。RankLow.lean 的 rowOrder_winner、low_order_compare、sPower_h_ratio、low_order_squeeze 处理 r≤−1，包括 r=−1，保留真实秩。RankAll.lean 的 extremizer_formula、all_order_bound、all_order_lim、all_order_sup 同时给出每一阶上确界、截断分布、统一短缺界、逐阶达极限。有限辅助全部取值范围单独追踪。
- C3（measurement 898–902）。RankExperiment.lean 的 experiment_recovery 使用 Info.Tables.Equivalent Set.univ，即每方向分别存在一个仅依赖输出的随机后处理核。value_invariant 从本轮 TablesLoss.lean 的分数平方损失得到正概率边上的后验不变。resolve 是按相同后验拆列的核，supports_of_same（正式名 supplies_of_same）在所有状态前先选定同一个零质量回退行。保留零列。p 为全支撑先验。双向已编译。
- T5（measurement 920–932）。RankProjection.lean 的 separate_at、atom_hat、projected_recovery 对任意一个目标点分离投影并取中心二阶差分，避开了求导。RankBinary.lean 的 binarySuccess_eq 正式展开条件独立二元标签的两种联合质量取最大。binary_inf 得到无限阶充要条件，cube_mark 保证 0<η<1/2 时标记在 (0,1)，共同背景可为任意固定信道，消去时无需额外结构。有限阶另行追踪。


## 补充验收

- T3 剩余范围已实际编译。RankMinimum.lean 的 key_order、rank_rectangle 以概率为首关键字，以坐标名次和打破并列，构造秩不低于两名次之积的最优排序。increments_min 和 increments_zero 证明所有阶下确界取到及 M=1 的精确退化值。RankStrict.lean 的 strict_increment 对任一存在非平凡后验、任意辅助及实数阶严格。RankInterpolation.lean 对所有次序线性量取有限最小值证明连续，仅在插值参数正时构造原字母表的辅助法，折叠端点不对零质量使用对数。RankRange.lean 的 increments_range 给出 M>1 的全部半开区间，连同 RankAll 三个主结果覆盖编号 T3。
- L3 剩余等号与严格性已实际编译。RankEquality.lean 的 gap_eq 对所有 r>−1 的等号逐后验、逐实现化为真实秩缺陷恒定，零阶用对数切线，非零阶用带符号幂切线。RankPenultimate.lean 的 fac_full 强制全支撑，fac_step 和 penultimate 排除第二大秩，harmonic_strict 覆盖 M,N>1。RankEqualityLaw.lean 的 harmonic_equality 给出 N=1 等号充要条件，其中 powerLaw 要求概率质量本身等于正系数乘 G^{−(1+r)}，系数逐后验独立。


- T5 其余部分已实际编译。RankSmooth.lean 中 SmoothNP 表示开区间内处处光滑且任一点附近均非多项式。RankODE.lean 的 ode_degree、powerProfile_ode、power_nonpoly 以二阶多项式微分恒等式比较最高次项，适用于任意实数 q>0、q≠1。RankEntropy.lean 的 binaryH_nonpoly 处理 q=1。RankRidge.lean 中 ridge_zero 用定向求导逐次消去非目标原子，每次求导保持 SmoothNP。RankFinite.lean 的 binary_open 和 binary_finite 覆盖任意非空开集及指定立方体，suppPost 丢弃零列。RankMark.lean 的 mark_joint 验证二元标签从状态按 a 独立抽样的联合质量，binary_inf_opt、binary_finite_opt 给出到 D3 真实增量上确界的桥接。与原文对有限阶所用解析延拓方法不同，此证明在给定开集内部已可识别后验。


- P14（capacity 307–313）。RankLabels.lean 的 ord_mem、codeSorted、rank_code_mean 将 Scale.ord 限制到正后验支撑，严格保留每一正标签的真实秩。RankSibson.lean 的 code_B 从正项支撑求和并显式恢复空列零贡献，按 induced_sum 合并重复输入。code_I_zero 用普通互信息定义，非零阶由 code_I 覆盖。RankMoving.lean 的 objective_identity 和 moving_fixed 先对同一编码器证明恒等式和界，moving 两端分别取极大，moving_error 证明对所有允许偏移统一的误差趋零。n≥1，K≥0 只用于误差极限。已实际编译。


- P7（observations 214–225）。RankOverlap.lean 的 hell、hell_value、hell_grid 对真实坐标零权按零次幂为一解释。RankGrid.lean 用齐次根坐标线性消元，每步消去一条非目标射线，次数不足可用目标正坐标补足。RankDirections.lean 的 directionsLe 通过覆盖全部非零列的至多 m 个代表表示方向数，direction_iff 验证非空列正比例当且仅当后验相等。finite_test 两方向使用严格 L=2m−1，保留所有非负整向量。已实际编译。
- L5（observations 342–348）。RankBranch.lean 的 branch_cancellation 先限制到非空分支，利用 hell_product 与 P7 取消正列，再以每个分支独立的后处理拼接，允许空分支任意选核。已实际编译。
- P8（observations 263–276）。RankRay.lean 的 extend、rayWeight、ray、retained、L 直接在加星号的实验和乘积重叠上定义，ray_eq 对 s<1 展开，零质量分支不参与，ray_zero、ray_slope、L_slope 覆盖零点。RankSlope.lean 的 projects 允许任何粗化映射 f，包含 (Y,Z) 到 Y 的投影。stateInfo_eq、state_slope 给出条件似然比与右导数；conditional_slope 在任意先验下保留正权状态，conditional_chain 实证进一步观察时的加法。已实际编译。
- L10（capacity 160–166）的隐藏层级编码步骤。RankHide.lean 位于 Info.Scale，hidden 允许编码器见整对，解码器只见输出。hide_level 使用独立均匀分块，只有恰好一个层级命中才计入下界，故先得到 hidden_lower 乘性界，随后给出所需减性界。与整体权重和模连续性的桥接由整合方负责。


- T7(ii)（observations 388–395）。RankParity.lean 的 parity 在所有子集上取指示列乘 1±符号，异类列权为零。signed_total 以固定状态外的一位翻转求归一化，parity_local 同一个置换作用于子集内所有状态。RankUniq.lean 的 preserves_positive、parity_pos、parity_neg 排除全局等价，cancels_iff、uniqueness 是完整双向结论。实验使用 Info.Bayes.Exp，包含任意有限非空输出集，dom A B 表示 A 模拟 B，iso 表示双向模拟。唯一性的定义按等价类计数。已实际编译。

- T7(i)（observations 383–392）。RankMerged.lean 用满支撑先验的非零后验原子作为输出，merged_iso、merged_reduced 证明保留等价类、去掉所有空列并按正比例正确合并。RankRefine.lean 中 refine_of_dom 先保留模拟标签和原答案，forest_compatible 为每个输出选一个状态重映射，再独立地填满所有答案，限制在目标分支时其余分量由常数核生成。RankReveal.lean 的 reveal_pair 精确刻画单分支揭示时哪些状态对能区分。RankRepeated.lean 由耦合抽取正比例列，no_repeated 把重复支撑情形化为有限非空同支撑列集合向自身真子集的单射。RankExistence.lean 由同一补充实验的行映射构造 gForest，再经 Incidence.lean 中 forest_iff 转到二分图无简单圈。existence 双向已实际编译。

- T7(iii) 及末句（observations 396–413、附录 190–241）。RankDisclose.lean 的 disclose 正是公用输出加状态私有输出，validA 逐状态为 (0,1]。disclose_mul、J_inverse、inverse_order 实证乘积逆元与比较。RankDecision.lean 由 Bayes.comparison 引出任意实报酬矩阵的列价值比较。spine_product_diff 及反向重标度证明其余列仅有单状态时可单向消去。RankExchange.lean 对合并后的 A 构造 q，RankCenter.lean 用先前 T5 分离定理得到正交证人。RankSplit.lean 的 bonus 非负并与乘积交换，RankAppend.lean 归一化并补公共余列，未拆列也以两相等半列呈现。product_compare 以所有列价值比较证正向，isolated_gap 以绝对值两动作实验在原状态空间精确给出缩放后的正差。RankCancel.lean 的 independent_factorization 含编号三部分与严格不可比较反例。已实际编译。
- C5（observations 494–519）。RankDivision.lean 用主下集表示等价类，cls_eq 及 cls_le 验证其等价关系和偏序。multiplication 是真正的 OrderIso，multiplication_formula 与 inverse_class 验证正向乘积、逆类的表示无关性。division 和 supplements_formula 对任一逆类代表给出 Bayes.supplements 描述和 Bayes.radius 零，RankProducts.lean 中 division_law 证明任意三代表的链式法则。已实际编译。
