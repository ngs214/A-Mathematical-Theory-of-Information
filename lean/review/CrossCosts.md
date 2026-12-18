# 观测替换、决策和猜测成本复核

依据 paper/sections 中的 LaTeX、review/links.txt 所列声明与 review/types.tsv 的类型打印，展开定义和主要证明核对。附录按 review/extra_agg.txt 另查 Rank.Sharp、Agg 等命名空间的源码。下文名称省略 Info 前缀。

## 状态、延续和共同编码

**D1、L1** 对照 substitution.tex 第 83–135 行与 Classes、GeneralClasses。Obs.Family 的每个延续有自己的可见答案字母表。same 比较整个概率律，包含随答复一起揭示的信息。classes、Q 使用商类型，determines 同时证明两个方向。Interchange.Family 对律的表示不限为有限型，exact_class 在实际像上给出相同判据，specializes 与有限版本衔接。Closed 要求事后每个延续都有事前延续实现其与 h 的复合，类型传输与输入无关。recursive 以此推出唯一的类间映射。minimal 把唯一性限制在任意充分记录的实际像上，避免对未出现的记录值作额外要求。successive、two_args 和 merged 分别覆盖复合、固定其余变量逐一替换以及合并后的不可恢复性。

**C1** 对照 substitution.tex 第 417–436 行与 Experiment、Tables、Dual。Tables.Supplies Set.univ 要求同一随机后处理核覆盖所有状态，不能按状态挑选规则。Bayes.value 只优化输出到行动的映射，Bayes.mix 和 achieves 证明允许随机化也不提高最大值。Task 包含全部先验和逐项 [0,1] 的实收益，允许零先验质量。Bayes.comparison 同时声明最坏状态总变差的最小值、任意有限非空行动集上 B 的最优奖励减 A 的最优奖励的上界、用目标输出作行动的等号见证和全任务支配等价于一次随机后处理。四项方向一致。

**L2** 对照 substitution.tex 第 461–477 行与 Orbit。Symmetry 同时指定行列置换，保持 B 并只要求在正支撑的二元组上传递。supportReward 恰为正支撑指示除以状态数。orbit_overlap 对任意资源和正价格给出 min(1,t h)。没有对资源添加对称性。原实现把群平均施于可实现信道，sim_sym 给出共享随机实现，ratio 只在正支撑做比值。复核时另在 ScaleOrbit 验证了正文对偶证明。trim_dot、trim_cost、norm_bounds 覆盖支撑外清零，permute_cost 处理任意行列置换，H_convex 与 N_convex 处理有限混合。dual_average 从任一原始最优矩阵推出平均后可行最优且为 u 倍支撑收益，scalar_max 对所有 0 ≤ u ≤ 1 给出精确最大值，证明不调用 orbit_overlap。

**P4** 对照 composition.tex 第 11–43 行与 Simultaneous、TablesGeometry。simultaneous 左边仅有一个 Sim 及一个整表输出信道，随机种子在所有状态前选定，编码器不能读题号。component_score 取所问题目的投影，weighted_dot 按任意概率向量拆开期望。收益和目标可取任意实数，故涵盖文中取值。guarantee_geometry 对原范围给出非负保证集非空、紧、凸、向下封闭。主命题用有限极小极大证明。另在 ScaleProjection 实证正文最近点构造，distanceSq 是欧氏距离平方，nearest_separator 给出取到最小值的 v、v ≤ s、投影内积不等式及按 s−v 归一化的严格分离权向量。

## 聚合与插入

**P2** 对照 measurement.tex 第 97–135 行与 AggInsert。Job 逐项要求权重非负、时间严格为正。completion 计入成功测试的时间，C_min 证明按比值排序的 C 是所有列表排列的可达最小值。列表允许重复和空表。curve_min 在有限的下标集合上取最小，故相同候选项的不同出现仍可分别选择。insertion 保留单位时间、任意 s ≥ 0 及扣除自身的 s，C_extension 保留每个新增项的时间因子及自身总成本。

**T2** 对照 measurement.tex 第 183–279 行与 AggBlock、AggCount、AggScalar。Score 定义在正实数的有序列表上，约束和表示式仅用于非空块。AxA 明确要求单项变化与原权无关且变化的绝对值在一附近有上界，AxB 为四个可不同长度的非空块的双边界。scalar 保留 F((1)) = 0、b ≠ 0，a 可以为零，b 可以为负。AxB.smul 两个符号均处理。Powers 同时含 S 的幂和表示和 F 的二进对数表示。scalar_order 单独对 a ≠ 0 及整体尺度律证明替换保序版，Preserves 允许两边上下文为空。原证明的单位列表逼近在 ones_log 中，val_add 使用正有理数的上下逼近，不预设拼接运算连续。ScaleReplica 补证任意上下文的单次复制增量、任意符号 b 的归一化单位表值和有理数幂的逐项替换。rational_sum 用已证实数幂和式取特例，rational_replacement 直接通过尺度律给出副本与单项同分。

**P3** 对照 measurement.tex 第 301–360 行与 Agg。Admissible 只要求非空正数对列的正值、等比例拆分、同分块替换、对角校准、单项相等在两个单位独立改变后保持、j(x,1) 在一附近有单侧上界。二项拆分与两块替换可在任意上下文反复使用。twoCosts 给出所有实数阶中的存在唯一及逆向成立，order 用 log₂ j(2,1)，term_ratio 和 Z_exchange 给出两种逐项公式和阶数反射。连续性由同态与局部上界推出。

**C9** 对照 app_measurement.tex 第 134–186 行与 AggSupport、AggPrice、AggArea、AggRecovery。Rank.Law 在正质量样本空间上编码原联合律，Values 是实际出现的观测。细后验的支撑通过 inc 嵌入粗后验，jobs 把缺失的细权重补零，以正的粗后验质量作时间。insertion_prices 确实是 P2 的最优成本增量。observed 用同一个辅助符号求粗秩与细秩之比，任意并列顺序均可。recovery 的两个期望在逐观测取绝对面积或上确界之后计算。uniformError 对全部 s > 0 取实数上确界，有逐点统一上界。area 令 s = 2^t 在实轴积分，area_aux 证明可积，isometry 与 price_bounds 给出上界。mean_area 右边采用 H(X|f(Y))−H(X|Y)，因粗观测为细观测的确定函数，即原文 I(X;Y|f(Y))。

## 附录调和量与极值

- 第 3–46 行。share_aux、mu_product、mu、nu 和 defect_ratio 令 μ 为幂归一后的乘积律，ν 由真实秩倒数归一。shortfall_power 的最后因子为阶 1+ρ 的加权幂和，z_sign 单独把扩展实数的符号定理特化为两份额律的有限幂和界。mean_log 在零阶取 log₂ c 减相对熵。match_iff、match_defect 使用真正的逐项等号，gap_eq 与 harmonic_equality 保留每个正概率后验均达到支撑上限的条件。N > 1 且表非平凡的严格性由 penultimate 路线处理。
- 第 56–79 行。Trial 量化任意有限样本空间及其上的 X、A、B，支撑上限施加在 X 的实际像，两个观察的像可各自变化。Orders 是按真实后验优先级降序的秩双射，平局分配任意。Trial.measure 在联合律与独立同一调和辅助的乘积上求误差函数期望，err_eq 的符号为 D_B−D_A。half_sharp 给出两边各自的最大值，both_sharp 给出绝对值指数减一的上确界。no_attainment 是 d ≥ 3 时对每一个试验的严格不等式。
- 第 81–101 行。paired 在布尔分支和两个符号上给出全正支撑概率律。joint_see、observe、given 核实后验和边缘。R_exact、D_heavy 与 heavy_min 核实头部及两缺陷指数的较小值。原 D_light 给出严格分离，ScaleSharp 文件中补充的 Rank.Sharp.light_defect_bound，直接给出原文 (d−1)/(εNd) 下界。three_branches 和 pair_state 显示完整三元律及 X 均匀。near_unshifted 对任意合法秩顺序给出未减一的期望等式，near_lower 用右极限逼近，singleton 处理 d = 1。
- 第 103–117 行。extremal 迫使两边每个后验支撑均为 d，且每个有效试验至少一侧缺陷为零。integer_ratio 给出所有比值均为正整数，补充的 first_floors 直接给出取整和的连等。unique_first、rare_first 和 first_prob 推出每侧在首项条件下的事件概率至多 1/d。没有假设两个观测独立。
- 第 119–131 行及第 69–74 行。paired_Lr 对固定律和每个有限实 r ≥ 1 成立。small 在同一块长界之后量化全部允许律，uniformP 再量化任意正误差阈。growing 的三类等价分别成立，slow 的自然对数比与底二对数比相同。not_slow 提取严格递增子列，lights 保留重质量 3/4 和每个轻质量 1/(4m)。light_steps 写出严格秩界及误差对数式。light_probability 的谐和差使用自然数整除，tail_liminf 下界为 min(η,1)/4，truncated_lower 另给有限长度估计。

## 结论

本次所查编号项及 Sharp 主断言均与原文一致。复核时发现几项证明中间式原先只通过替代推导覆盖，现已在 ScaleSharp、ScaleProjection、ScaleOrbit、ScaleReplica 补证并编译，复核增补索引见 review/extra_bounds.txt。
