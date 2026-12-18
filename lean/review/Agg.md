# 第 II 节及附录 A 的对照

主声明在 Info.Agg，调和与尖锐性扩充在 Info.Rank.Sharp，模块为 Information.Agg*。对应的完整 Lean 类型以源码与统一审计输出为准。本文档是证明作者的语义自检，尚需独立复核。源文的 log 用 Real.logb 2，ln 用 Real.log。

|位置|声明|核对|
|---|---|---|
|measurement.tex 97–135 P2|completion, C_min, C_floor, sort_order, floor_bound, floor_achieved, insertion, curve_min, choice_eq, C_extension|Jobs 是任意有限列表，允许空表及同值重复。Job.weight≥0、time>0。completion t 将已用时间逐项累加并按权收费。所有排列下 IsLeast 保证取得。curve_min 在任意位置子集上命题成立，位置类型 Fin A.length 保留重复项。插入允许 s=0。|
|137–152|minimal, curve_counterexample|双向证毕，对所有 B 量化，及原文两表成本四和三。|
|154–173|curve_append, slopes, jump, curve_integral, lost_at_zero, invisible, moment_add, moment_tensor, tensor_curve, tensor_congr|任意有限原子测度按测试函数加权和表示。左右导数使用 derivWithin，乘积积分允许零项，对正权输入可由两条曲线恢复。|
|183–245|AxA, axA_iff, AxB, upper_iff, AxB.change, AxB.order, AxB.scaleLaw, AxB.tensor|W 为正实数子类型，Block 为有序列表。F 形式上作用于空表，但假设与结论从不约束 F []。AxA 对任意正 x,y,t 量化并在 t=1 邻域对其单位增量绝对值设界。logHomo 由加法同态局部有界导出连续性及实线性。Preserves 允许左右空列表。|
|251–279 T2|scalar, scalar_order, ones_mul, ones_le, ones_log, between, val_add, S_add|两条 iff，b≠0。保序版另假设 a≠0，整表尺度律与保序的合取替代 A、B。b 的两种符号由 AxB.smul 处理。证明用任意两表 S 比值的上下有理切分与单位表比较，一并覆盖 a=0。S、a、b 均由 F 原定义给出。|
|287–296|binary_round, normalize, phi_zero, phi_reciprocal|以掩码任选每个候选保留两个副本或倍重，证明最坏增量可达，b>0 时给出归一化及零次和倒数关系。|
|313–360 P3|Admissible, Admissible.add, Admissible.mul, Admissible.sum, Z_admissible, term_ratio, Z_order, twoCosts, Z_exchange|正二元列表。两正向量共线按交叉乘积相等刻画，拆分要求两项列表与其和的单项表等分。subst 要求任何非空两块均可替换，因而可扩展到任意上下文。units 是任意坐标缩放后保持同分。Near 仅设局部上界。twoCosts 为存在唯一 p 的 iff，Admissible.sum 和 Z_order 指明参数 log₂ j(2,1)。|
|362–386|Z_change, Z_append, Z_tensor, Z_symmetry, powerSum_unitCost|正列表换单位、拼接、张量、交换不变性唯一及单价关系，paired_integral 给出原子矩，log_doubling 与 sqrt_score 给出倍增和唯一对称的显式值。|
|app_measurement.tex 133–155 C9|price_identity, trueL, L_eq, L_curve, insertion_prices, mean_area, recovery|采用 Rank.Law 正支撑样本 Ω。外部空概率项可由 Rank.restrictLaw 处理。任意 W 表示原稿 Y，f ∘ W 表示 A。inc 将细后验行嵌入粗后验行，zeroExtend、jobs 补齐细分布的零权项，再由 L_curve 和 insertion_prices 接回 P2 的实际最优成本。truth 是 log₂(a/b)，observed 是同一辅助样本下实际排名之比的对数。任意平局处理、每个 n+1>0，recovery 证明期望面积和期望上确界范数均收敛。mean_area 为 H(X given f(W))−H(X given W)，即这里的条件互信息。|
|app_measurement.tex 156–188|signed, isometry, psi_lipschitz, area_aux, area_bound, price_bounds, price_finite, limit_saving|令 t=log₂ s，面积定义为全实线 t 上的 Lebesgue 积分。对尾部证明可积，逐项证明绝对面积恒等式、实数正价格上确界界、有限长度 log₂(2 h(dN)/h(N)−1) 及均值极限。gap_TV 证明补零后的单位价差等于 TV。|

## 非编号补充结论

- measurement 104–285 的单位猜测最小值、斜率极值、三项统计量的双公理、两倍三倍混合界、等长稳定与变长反例、二元运算在 AggUnits、AggStats、AggBinary 等模块。表述中对列表内容没有额外限制。稳定式以每坐标误差共同上界代替有限最大值，允许取最大值本身。
- measurement 388–417 在 AggEndpoint、AggSign、AggKL。zExt 是 EReal 的分段函数，零项在不同阶下明确区分。D1 既覆盖有限相对熵又覆盖无穷值，KL_area 的测度取对数价为变量，奇异情形以非负积分得到无穷。
- app_measurement 3–53 的主不等式和等号律见 Rank.md。AggShares、AggHarmonic 给出附录明确写出的两种归一化份额、名次、幂矩比和相对熵等式，使用相同的 Law、Sorted、V、moment、defect、Agg.zFinite。mu 是 Info.Law，nu 是正支撑 Rank.Law。二者同分与缺陷恒定的等价另由 match_defect 验证。
- app_measurement 56–117 在 AggSharp、AggKernel、AggHeavy、AggSup、AggMinimal、AggStrict。Trial 对有限样本空间、任意目标与观察函数、两侧合法并列次序量化，以实现值限制目标支撑，且始终使用同一辅助。half_sharp 的 IsGreatest 保证两侧均可达。both_sharp 用 IsLUB，不将上确界偷换为最大值。三分支律由一个公平布尔位与条件对称核建模。对角质量拆到两位，非对角质量各为 ε/(d(d−1))。near_exact 直接计算该律的双侧指数超额。no_attainment 以首位缺陷的概率界证明 d≥3 时所有律均严格。
- app_measurement 119–131 在 AggLight、AggTail、AggGrowth、AggUniform、AggSubseq。uniformP 的量词为任意事件阈值和误差上限，最终对所有正长度及该长度支撑约束下的所有联合律和并列次序成立。small 表示非负误差的期望最终小于任意正数，Lʳ 用 r 次幂矩趋零表示。growing 包含三条等价。slow 用实对数商趋零表示，N=0,1 不参与极限。分别证明单重多轻的真实法则、精确概率、严格递增子列与下极限常数。
- app_measurement 191–212 在 AggPosterior、AggMoments、AggSibson。price_moments 是指定正质量输出下的 TendstoUniformlyOn，对任意正实紧区间、真实排序与同一辅助成立。post_Psi 对任意信道输入律，逐输出取幂根后求和，空输出使用原输入律作为任意合法回退。

逐断言与声明的机器可读对应见 extra_agg.txt。

每个模块独立调用 scripts/check.sh，日志在 logs/同名.log。无告警时日志可为空。本文档未声称覆盖未列出的非编号断言。
