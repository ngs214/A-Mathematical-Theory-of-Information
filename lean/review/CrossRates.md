# T3、T4、T5 和 P14 交叉复核

依据本次解压稿和当前 Lean 工程中的定义及证明，以下声明均省略 Info 前缀。对编号命题没有发现削弱结论、变更顺序或额外限制。补充的独立未编号断言列在各项末段。

## T3

measurement 424–432、536–550 对照 RankCost、RankAll、RankRange、RankMinimum、RankInterpolation、RankStrict。Rank.Law 是在正支撑上给出的分布，RankAtoms 的 restrictLaw、support_sum 从 Info.Law 去掉空原子且保持期望，RankLaw 的 obs、post、disintegrate 对任意联合样本按实际观测和实际后验支撑分解。P 和 A 可以逐后验使用不同的有限类型，因而不要求所有观测下的候选集合相同。最大支撑 M 可直接作为 all_order_bound 中的 d。increments_range 的假设是存在某行大小大于一，increments_zero 的假设是每行至多一，二者恰好区分 M>1 和 M=1。

condCost 在一切非零阶先取后验秩矩再按 P 平均，最后取对数除以阶数。r=0 是平均对数秩。increment 使用独立同一个辅助，increments 遍历所有有限正支撑和所有其上的分布。all_order_sup 在 r=−1 使用低阶分支，extremizer_formula 在该点及更低阶为均匀律，all_order_bound 的上界未依赖 r。all_order_lim 以 n+1 遍历所有正截断。strict_increment 给出有限辅助达不到上端，increments_min 给出最小值。interpolate 只需在闭区间上连续的有限个线性函数最小值，然后证明得到的混合参数严格为正，避免对折叠端点的零项做正数运算。

复核前另缺 measurement 593–595 这一步更强的严格下界。现由 ScaleMinStrict 的 Scale.min_increment_strict 实证。ScaleProductRanks、ScaleAverageRanks 补齐 607–625，独立复制写成递归乘积，证明所有实阶按每个块长取值时的归一化误差趋零，固定非零阶的对数矩极限包括 r=−1。

## T4

measurement 641–661 对照 RankAtoms、RankLaw、RankDensity。Values 为有限正支撑样本上的实际值域，Row 为给定观察的实际支撑。prob_eq 是联合原子除以观测原子，分母严格正。Orders 可任取符合非增条件的排列，priority_iff 与真实乘积概率排序双向等价。saving、density 的分子分母方向和原文一致，err_eq 的两个缺陷在同一对 (ω,j) 上相减。paired_ranks 中 d 控制 X 的整个支撑，右端用自然对数，指数和缺陷用底二。paired_Lr 证明任意固定实数 r≥1 的绝对 r 次矩趋零，允许每个 n 各自选择并列次序。它甚至允许两个未知量不同，取 U=X 即 T4。没有对不同 n 的耦合作额外要求。

## T5

measurement 842–851、920–932 对照 RankBinary、RankFinite、RankMark、RankExperiment。状态先验是满支撑 Rank.Law。输出列概率可以为零，suppPost_mem 和 value_on 只让非空列产生贡献。mark_joint 展开先验、观察条件律和二元标记概率的乘积，binary_inf_opt、binary_finite_opt 各自接到条件秩增量的上确界。gainFinite 在 q=1 使用二元 Shannon 熵，其他有限阶在后验范数取期望后求对数，gainInf 使用负对数最优成功率。已知背景 B 同时固定在两侧，允许任意公用 B，故适用于原文 B 是两边输出投影的情形。Equivalent Set.univ 是逐状态的双向随机输出后处理。binary_finite、binary_open、binary_inf 均为双向断言，openMarks 含开性、非空和立方体内部三条件，无限阶只需要所述中心立方体。binary_inf 只假定 η 正，取 η<1/2 时 cube_mark 保证每个实际标记概率都在开区间内。

## P14

capacity 267–324 对照 RankLabels、RankSibson、RankMoving、Moments、ScaleSibson。标签在 Fin M 上均匀，编码器是任意函数。posY、posI 依次丢弃零输出和该列中的零后验标签，ord_mem 和 code_rank 证明每一正标签的实际秩完全不变。rank_code_mean 使用排列最优性消去并列，disintegrate_code 回到原联合期望。code_B 先按每一标签取幂，再用 induced_sum 归并重复编码，空列由 drop_null 补回。code_I_zero 另证普通互信息。moving_fixed 先固定编码器，moving 再以两方向各自的有限极大元比较，未要求同一函数在两问题中同时最优。n 是正块长，t<n 可为负或零。moving_error 给出误差趋零，另由 ScaleMinStrict 的 Scale.moving_uniform、Scale.moving_bigO 证明 324 行的定量阶，最终界对所有 t<n 和所有有限信道同时有效。

## 补充复核 · measurement 的六个新增模块

复核范围为 AggFinest、AggDisplay、AggDisplayed、AggLayered、AggAlloc、AggOrderLimit 及下述直接依赖。按论文行号核对了量词、概率支撑、极值、取等可能性及极限。六份对应的开发编译日志均无诊断。本次仅做独立语义复核，整库干净重建与递归公理检查另记。

### 候选计费与双成本 · AggDisplayed

- 第 97–105 行。Job 允许权重为零并要求时长严格正。bill 以从零开始的 j 取前 j+1 项，计入成功测试。bill_eq 包含任意起始时间，prefix_min 在零起始时间对所有排列给出 IsLeast，兼顾可达和下界。列表保留重复候选。
- 第 195–204 行。singleton_scale 仅用单项归一化和 AxA。系数 a 是 F((2))，对所有正 t、x 都是同一系数，对数底为二。
- 第 337–357 行。Admissible.separate 遍历任意非空正数对列表。scaled 的两个代表正是单项 J 值，逐坐标相乘后保持分数。from_ratio 的比例是第一成本除以第二成本，外因子是第二成本。对照 Agg.lean，前提包含正性、比例拆分、替换、对角标定、独立换单位和局部上界，无预设幂律。
- 第 388–400 行。invisible_probability 使用允许零概率的 Info.Law。firstLimit 只累计 P 严格正处的 Q 质量。结合 AggEndpoint 的 endpoints 和 zero_event，事件 Pᵢ=0 给出跳跃本身，且在所有 P 零测事件中达到最大值。

### 调度与最优份额 · AggDisplay、AggAlloc

第 434–450、483–484 行。Rank.Law 在实际正支撑上定义。优先级取 qᵢ/j 并降序排列，等价于按 j/qᵢ 升序。schedule_factor 先按辅助本身的概率排列每行，再用任意合法的调度排列，允许并列。上下两步比较同乘 ρ，ρ<0 时除回去即反向，ρ>0 时保向。ρ=0 时这条式子不提供信息，由 schedule_entropy 单独取 q=a 比较平均对数秩。因子为同一个辅助的秩矩，独立性来自 pair 的乘积律。

第 451–466、485–487 行。bound 的变量是每项严格正、总和为一的份额。optimize 和 block_optimize 分别给出正阶下确界和负阶上确界。块内分配 t qᵢ 的最优贡献为 t 的负 ρ 次幂乘 A。正数 t 无须额外假定小于一。A_replace、A_order 比较拼接相同其余候选后的值，索引为不交和，重复权重不会被消去。A_single 给出单项尺度 A((t))=t。RankBlock 的 factor、equal_factor 和 equal_share 还给出 ρ>−1 且非零时两等权行的值和唯一最优份额。补核 AllocScale.lean 后，第 463 行的整块尺度和对数保序均已覆盖。timesWeight 在同一索引上把每个权重乘以任意 t>0，保持非负且至少一项为正，涵盖论文的全部正权块。scaled_factor 对所有实阶给出 A(tw)=t A(w)。ρ>−1 时从幂和中提出 t 的 p 次幂再取 1/p 次幂，ρ≤−1 时按最大值证明，边界 ρ=−1 归入后一支。unit_increment 由正性给出整块对数分数恰增加 log₂ t，log_substitution 证明在两块拼接相同其余候选后，对数分数仍保序。开发编译日志无诊断。

低阶分支用最大权重和向最大行集中的正份额极限。上确界可能取到，例如 ρ=−1 且所有权重相等时任意正份额均达上界。索引中原先把低阶一概记为不取到的措辞已更正。这里的份额优化与第 548–549 行有限辅助的增量上端点是两个问题。

第 585–592 行。productCost 用同一观察分支上的真实后验秩乘独立辅助秩，乘积本身不要求构成排列。product_cost 在非零阶先平均再取对数，零阶直接平均对数。它同时给出乘积成本可加和联合成本下界。所用 RankMinimum.min_increment 经 rank_rectangle、min_schedule 处理并列和每个矩形中的前驱。

### 低阶界和一致极限 · AggFinest、AggOrderLimit

- 第 46–57 行。fair_ratios 遍历全部有限正支撑初始律。fair_supremum 对每一个有限律给出严格小于二，利用长度 n+1 的均匀律逼近二，同时证明上确界和不取到。
- 第 424–432 行。supportMax_spec 以正概率观察的实际后验支撑为索引，证明最大值正、逐支撑上界和存在取等观察，不要求各行长度一致。
- 第 570–581 行。z hn (−1) 为 N 点均匀律。uniform_winner 构造使选中的一条最大行整体在先的概率排序，其他等大行无须同时在先。exact_low_squeeze 给出逐行矩比的双向界，d 允许取任意公共支撑上界。sPower_average 将 sₙ/hₙ 写成正权 1/j 归一化后的均值，RankLow.sPower_h_ratio 提供单调性。finer_shortfall 在观察平均之后保留 1/|ρ|，再放宽到调和数比，包含 ρ=−1。
- 第 545–548、582–583 行。orders_uniform 在给定 M>0 与 ε>0 后，先选对截断长度的最终阈值，再量化观察类型、各支撑类型、所有正支撑律和所有实阶。故同一阈值适用于全部允许的源与阶数。辅助为 extremizer (n+1) ρ，随阶数改变。误差比较实际增量和有限辅助集合的上确界 U。

### 两种有限增量 · AggLayered

第 602–605 行。按论文参考文献指定版本核对了 Li 的定义 1 式 (6) 和命题 24。前者按递减概率排序，后者确实包含独立辅助的上确界。见 [Li, arXiv:2501.13736v4，第 5、18 页](https://arxiv.org/pdf/2501.13736v4)。layered 用实际秩回写加权和，首项的零乘对数贡献为零，支撑外的零质量项可省略。distinct_increments 取确定辅助和独立公平位，两个有限增量分别是 1/2 与 1，足以证明两种费用可有不同有限增量。引用 Li 的上确界是文献背景，六份新增文件未将其作为前提或声称已另行机器证明。

