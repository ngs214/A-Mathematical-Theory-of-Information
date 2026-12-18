# 标尺与精确替换核对

底本 sections/comparisons.tex。以下声明在 Info.Scale。X ≤ Y 表示 Y 能替换 X。主工程的 Sim 用同一随机种子服务所有输入。

* L7（12–27）任意预序，实标号 t 的参照系 J 按 t 的大小排序，上下两个集合在每一对象处都非空。Ref.interval : {z | ∃ f, R.Cal f ∧ f U = z} = Set.Icc (R.low U) (R.high U)。端点有界从非空与传递性推出。标号可重复，取索引 D 与实函数 t : D → ℝ，本文的子集是 D := ↥S，t := Subtype.val 的特殊情形。
* L7 后半 Ref.criterion 为三条 ↔ 各与端点相等作比较。可达同时含值与顺序见证。稠密性只用到每个严格端点间隙有参照，dense_gap 从区间内的次序稠密推出此条件。
* P12（42–60）两类函数的值集、弱条件下同一值集、对每个正整数的估计和上确界、下确界及极限。第一值集 exact_interval 已直接用真实 Sim。第二值集使用 b_tag_upper : (b (tag A n)).val - n.val * r A ≤ min (card A.X) (card A.Y) - (a A).val（转到实数）。直接在有限集合上最小化所有尾计数平方和并交换双样本，实现取整界，也核对整除情形。与原文圆周平移证明独立。
* T8（118–134）scalar_exact 用 S : Set Chan 表示任意类，只在 S 上量化完整标尺，而第六项在全体信道上量化加性函数后在 S 上检验。输入输出非空，任意有限底集。校准针对所有正整数索引的无噪声信道。闭性保留任意大的整数而非全部整数。证明不依赖 P12 的取整界，直接构造保序、加性、校准的两个端点，从第六项推出端点相同。反向由双向模拟推出全部校准保序函数取值一致。唯一性依赖 i，若无此条件，标尺可能不存在。
* operations.tex 参考计数定义及说明，ScaleCount.lower_iff 从模拟抽取零误码种子，反向从不相交支撑构造编码解码。upper_iff 用 Nat.find 取实际模拟的最小预算，of_maps 提供有界映射分解到模拟的构造。r 在 ScaleRange.min_maps 的有限维紧集上达到，r_mono 允许独立种子的复合。ScaleTag.tag_law 核对标签的联合分布，one_tag, succ_tag 在模拟关系下证明直和展开，a_tag 和 r_tag 给出 L6 的两个精确缩放式，reference_bound 给出其推论。eq_reverse 是 L6 重叠不等式的等号特例，一般式由下文的 overlap_bound 给出。


## 编译通过的编号结果与补充说明

* P12 全项现已由 ScaleIntervals.scalar_range（全名 Info.Scale.scalar_range）组合。对正整数 n 用 ℕ+，sSup 和 sInf 按实际 Set.range，极限为 atTop。ScaleBalance 中的证明使用 balanced。两支正质量样本各交换一个分量，选择跨越违反阈值的最近值，使所有受影响的尾计数差都至少为二，从而严格降低总平方和。ceil_bound、relabel、draw_realizes、draw_bound、tail_bound、integer_tails 覆盖每个标签的边缘、和的上界、尾和的取整误差与整除精确值。ScaleQuantile、ScaleRotation、ScaleRotationLaw、ScaleRotated 再按原文用 Lebesgue 均匀随机平移构造。Shift.quantile_ordered 用非降像大小分割半开单位区间，Shift.vector_formula 在每个标签取 frac(U+j/n)，Shift.fiber_volume 和 Shift.per_label 核验所取映射的边缘律。Shift.grid_count 用长度为 1/n 的格子中两个不同点不可能重合证明取整界。Shift.actual_map 和 Shift.actual_count 给出真实模拟及逐种子上界，Shift.rotated_bound 直接推出原误差。约定 n 为正，未给空参考信道数值。
* L6（operations 238–248）simulation_range 汇总三式与推论。truncate_map 给出循环窗口的方案，固定输出按均匀平移至少以 a/R 概率保留。ScaleSubsets 的 subset_inclusion 和 subset_truncate 另按原文在像上均匀抽取规定大小的全部子集，对每个输入验证恰以 a/R 概率保留。overlap_bound 用同一模拟方案的逐行公共质量及 reciprocal_bound 的显式切线证明。每个实际 R 在正质量上至少为 a，且 a≥1。to_maps 和 of_maps 双向核验 operations 224–230。
* E2（276–295）ternary_erasure。Fin 3 到 Fin 4，3 表示擦除，fair 的 0、1 各半。emap_ok、r_E_le 核验恒擦与全对混合，enum_E 在 Lean 内核穷举三输入四输出函数，avg_correct、r_E_ge、not_two_E 据此得下界。borrow_E 使用论文中的 encE、decE 直接逐格验证联合分布。
* P11（324–332）two_minimal 与 bit_cancel。保留“借用但返还”联合要求。sufficient X 写作 tag E 2 ≤ tag X 2。times_tag 与 times_comm 已证明等价于论文相反的乘积坐标顺序。intersects 在 ¬ J 2 ≤ A 下推出任意两行支撑相交，bit_cancel 对每一正质量种子固定目标位，证明源位不随状态变，然后复用原始种子分布恢复模拟。minimal、least 均在预序中定义，min_iff 精确刻画两个最小等价类，two_minimal 另排除最小元（least）。
* P9（39–50）compose_values 对任意实矩阵成立，覆盖非负矩阵，定义 H 与正文一致。rest 保留原状态全域，把不在集合中的状态收益置零，原始权重不重新归一。combine_gain 直接证明两部分的优化分解，允许空部分。response 保留整张响应表，times_gain 由联合译码与柯里化转换。rest_N、response_N 同时核验 operations 103–106。
* C6（71–76）Algebra 是 Chan 的 Antisymmetrization 商再加 WithBot。Algebra.cls_eq 与 Algebra.cls_le 核对互相模拟与次序，Class 实例为 CommSemiring Algebra 和 PartialOrder Algebra，Algebra.zero_le、Algebra.ordered、Algebra.one_ref 分别证明底、两种运算的保序和单位元。Algebra.tag_mul、Algebra.tag_add 证明带标签乘积在商中等于 n 重直和。
* P10（136–146）change_background 汇总两种拆项、交互对称与最大损失上界。直接依赖 product_loss，后者通过 unrestricted 的见证任务与 response_N 保范数性质推出，不依赖任何假设的“组合稳定性”。

以上编译证据见 logs/Scale*.log，空日志对应无诊断。函数签名与公理依赖以统一工程独立审计为准。

## 传输、模拟、谱与无记忆信道

* P13。ScaleSim.list_sim 汇总三条不等式。pm 是 unrestricted 的支持指示矩阵最优值，pm_best 给出最优确定性码的实际成功率，pm_loss 把误差与一减最优成功率连接，pm_antitone 给出限制到较少消息时的单调性。simErr 使用真实的共享随机模拟最坏行损失。ScaleReject.reject_price 通过共享的顺序提议及接受随机表构造模拟。ScaleGreedy 贪心增加编码点，导出相同的几何级数下界。geom_middle 配对等差指数，geom_price 用有限和单调性。ScaleBinomial 单独核对文中的二项分布期望 reciprocal_binomial、单调性 marked_mono、有限码下界 average_marked 以及 mark_ends、mark_log_concave。编号结果的证明不依赖这些单独核对的公式。
* L8。ScaleWindow.window 与 window_values。mass 给出自然数上逐点概率，law_total 核验总和为一，law_tail、law_below、law_above 展开原文三个尾概率。prob 对事件取带指示的可数和，两个窗口分别取右端开与闭，标签单个整数，损失对所有归一化非负任务。
* L9。ScaleThreshold.rank_four 与 ScaleRankRates.rank_two。G 与 Z 按均匀标签的后验秩定义，threshold 按编码器取最优。Z_bound、Z_iff、threshold_eq 核验取值与列表长度。整数 n>0，实 K，正消息数和模拟预算 ℕ+。lists_power 的下界使用贪心递推。渐近式在任意有限信道序列上使用 Ctx、Csim 的扩展实数上确界与下确界定义，保留四个推理方向及严格与非严格端点。
* P15。ScaleSpectrumTest.two_tests。每个有限输入信道都允许任意先验。Tie 给排序提供一致的择平方法，后验按未归一化的同列概率排序，零概率点由 chance 的权重去掉。likelihood_lower、likelihood_upper 给信息密度的比较。秩比较下界用 prefix_linear 对概率向量逐层分解以及贪心码，上界用先验均匀且选取不同编码点的信道子集。取整误差用上取整减一。
* C11。ScaleSpectrumRates.information_spectra。lowSpec 和 highSpec 对任意变化的先验序列和严格概率尾取上下谱，允许无穷。approx_prior 按 1/(n+1) 逐次近似取最优，ScaleTestRates 在两种统计量共享的比较式上证明四个阈值方向。ScalePrior.test_thresholds 给出全实数阈值式。ScaleDeviation.cubic_bound 对实际先验支撑和任意并列处理给出绝对对数差超出 3 log n 的概率上界。ScaleSummable 对两种增长条件分别证明可和。ScaleCoupling.same_prior_ae 对任意各块联合分布正确的耦合，仅用第一 Borel–Cantelli 引理。ScalePrior.same_prior 在优化之前逐个先验证明两类上下谱相同。
* L11。ScaleRounding.products 汇总全部结论。ScaleSibson 从有限分布定义 Ψ、I、C、D 和经验分布的最优值 Chat。ScaleDeriv 和 ScaleContinuous 同时允许先验与 p 变化，包括随先验消失的输出。ratio_bound 对导数与基底的比值作界，tend_Droot 在零列用夹逼及 x log x 连续性，derivative_one 直接展开到互信息。mean_Ip 用中值定理处理可去奇点。lawCompact 与 cap_max 显示最大值取得。ByOrder 在 p 小于 1 时反向。ScaleProduct.psi_conditional 归一化第二输入权重，零总重可选任意分布，psi_indep 给出独立达到。ScaleDirect 用加权 Jensen 及反幂得到极值与最优支路概率，并直接验证所有恒等信道。连续性把两种运算传到 p=1。round_law 将各纤维的上取整数嵌入标签全集，未用位置任意赋值，rounded_gap 给完整非负误差和上界。
* C8。ScaleMemoryless.iid 从单点恒等信道起递归独立乘积，Cp_iid 和 iid_inputs 对所有 n 精确。iid_moving 用实际输入数与 words 比值趋零及 n(p−1)→t，iid_first 应用 T11。ScaleShannon.shannon 证明互信息最大值和两个速率相等，并对任意正整数消息序列以扩展实数 limsup、liminf 定义严格低和严格高。strict_rates 的四个极限对所有在该速率可逆的序列有效，good_codes 给出低于容量时的编码与译码序列，strict_code 覆盖高于容量时任意编码译码，pm 已为所有方案的上界。capacity_order 证明无记忆信道间按容量排序。
* E3。ScaleBounded.bounded_tests 核验任意允许的 S、β，bounded_example 由任意 0<R<K、T>0 直接构造实例。branchSeries 是可见支路的直和，branch_lower、branch_upper、branch_sim 分别证明第二支路的成功、总成功率上界和用两倍第二支路输入数的精确模拟。branch_Dp 和 branch_bound 证明移动阶的容量等式与上界，branch_prefix 对第一支路证明事件概率达到一，并存在编码器，branch_Gamma 给出双边误差。极限使用任意固定测试 0<t≤T。
* E4。ScaleDiverging.diverging 允许满足趋于正无穷的任意实序列，rare_bounds 对每个 t>0 给出界，因此覆盖 t<n 和次线性序列。erasing_sim 以恒擦除作模拟，erasing_rank 与 rare_moment 证明恒等双射标记的下界，Gamma_range 给出上界。K≥0 包含论文所需正值。
