# 信道部分独立语义核对

本次核对 18 项编号结论，以及 app_spectrum 的末段。逐条对照已解包稿、导出类型和定义源码。下文声明除注明外都在 `Info.Scale`。相应的行号来自 `paper/sections`。干净重建和公理依赖以最终整合审计为准。

## 共同约定

`Chan` 存放有限非空输入、输出类型和逐行归一的 `Info.Law`。预序 `A ≤ B` 展开为 `Info.Sim B.W A.W`，即 B 可以模拟 A。共享种子分布置于所有输入和输出的量词之前。`Info.loss 1` 通过最坏输入的重叠定义，`Info.tv_common` 和 `Info.worst_tv` 把它连接到最坏行总变差。`Info.H` 取联合编码解码决策的最高收益。`Info.bits` 采用底二对数。

`Info.Scale.pm_best` 把 `pm` 连接到 m 条均匀消息的最优平均成功率，`pm_loss` 给出它和向无噪信道模拟的误差互补。`tx` 因此等价于平均传输误差趋零，`simulate` 对应反方向最优最坏行误差趋零。`Ctx` 与 `Csim` 分别对任意正整数消息序列的速率下极限取上确界、对任意正整数索引预算序列的速率上极限取下确界，使用扩展实数，未假定有限速率。所有块长极限沿正向无穷，序列的 n=0 项不改变结论。

## operations.tex

- P9，39–50 行。`compose_values` 允许任意实回报矩阵，覆盖非负情形。`plus` 的输入输出各带可见标记，`times` 的两个输入可任意配对，输出按条件独立直积。`rest` 使未选行回报为零，故保留原权重、允许空部分。`response` 的动作是全体输出到动作的函数，外层对另一编码器最大化。三式齐全。
- C6，71–76 行。`ScaleRing.lean` 用预序反对称化得到商，再加真正区别于每个商类的底元。`cls_eq` 和 `cls_le` 核对商相等与序，`CommSemiring` 实例给出两种运算的全部半环律，`ordered` 同时给出两运算的双变量保序，`one_ref` 对应 I₁。
- P10，136–146 行。`change_background` 在每个矩阵上给出两次加入的两个次序、交互差对称及最后的误差收缩。原增量按价值差向任意矩阵延伸。`product_loss` 比本处最后一式更一般。
- L6，238–248 行。`a` 由支撑两两不交的最多行数定义，`lower_iff` 给出无零错误传输判据。`rank` 是确定映射像的基数，`min_maps` 在实现整张信道的所有映射分布上证最小值取得，`r` 对此分布求平均。未按输入先验加权。`simulation_range` 的方向为 1−δ 至少 a/r，随标签 d 的两条等式和必要条件 d·r ≤ N 均有量化。
- E2，276–295 行。核对 `erasure` 的四个输出及各输入两项 1/2。共享位的 `encE` 在 v=b 时发送原三元标签，否则发 3，`decE` 在 3 时翻转 b。`borrow_E` 逐输入输出验证联合分布。`enum_E`、`valid_E` 与 `avg_correct` 排除两输出模拟，`ternary_erasure` 给出 r=2、a=1、b=3、借位四索引可行和无借位两索引不可行。
- P11，324–332 行。`sufficient` 的标签固定为 2，左右乘因交换律无差异。`two_minimal` 给出整个充分集为两个主上集之并、双向不可比较、任意充分对象极小当且仅当属于其中一个等价类、无最小者。等价类计数与原文一致。

## comparisons.tex

- L7，12–27 行。`Ref` 允许一般预序和由实数值 t 标定的索引族，任意 D⊆ℝ 可取子类型。所有对象的上下参照集非空，上下界由另一方向给出。`interval` 覆盖闭区间每个值，`criterion` 仅在指定对象处要求端点取得及严格间隙存在中间参照。`dense_gap` 从原文稠密性推出后者。
- P12，42–60 行。`M` 为全体信道上的校准保序且直和可加函数。`Weak` 仅要求校准保序和对所有 d 的标签齐次性。`scalar_range` 分别给出 [a,b]、[a,r]、弱条件同区间、对每个正整数 n 的两端误差界、上确界、下确界及极限。`dim` 是输入输出基数最小值。
- T8，118–134 行。`Complete` 的标量只定义于类 S，`Agree` 中的两个函数则定义于全体信道。`UnboundedTags` 对每个成员及每个自然数下界分别给出某个足够大的标签数。`scalar_exact` 给出六项互等和标定后的唯一性。交叉核对补入 `tag_product_eq` 和 `untagged_closed`，证明标签对象与 W⊗I_d 相等，因而 S 无须另加对等价类封闭的条件。
- P13，206–211 行。`list_sim` 的 m,N 各为任意正整数，与决策成功率和最坏行模拟误差的定义连接如前述。上界中的两个相邻消息数分别为 2N+1、2N。
- L8，285–298 行。`law_total`、`law_tail` 与 `mass_nonneg` 核对自然数上的概率律，尾概率在 k 处包含等号。`window` 的下界取半开区间补集并减 2⁻ᵇ，上界取闭区间补集。价值界分别用严格小于 k 和严格大于 l，量化 N(F)≤1。交叉核对补入 `window_values_all`，包括空状态集上价值恒零的退化矩阵。
- L9，331–355 行。`words` 先对 nr 取上整再取 2 的幂。`threshold` 在所有标签映射上求最高概率。`Z_iff` 与 `threshold_eq` 对齐真实秩与下整列表长度。`rank_four` 保留 n>0、0<r≤K、任意 l,N，第三式的上整指数减一就是 m/2。`rank_two` 对任意有限信道序列给出两侧四个蕴涵，未断言端点处收敛。

## capacity.tex 和 app_limits.tex

- L11，405–418 行。`Ip` 在 p=1 单独用原互信息，其他正阶用先按输入加权后取 1/p 次幂、再跨输出求和的 `Psi`。`Cp` 跨全部先验取上确界，`at_cap` 证取得。`Chat` 用均匀 M 标签推送，包含输入重复和零概率。`products` 的标尺、直和、直积覆盖 p>0，取整界仅在 p>1 且输入数严格小于 M 时使用，分母为 p−1。`cap_one` 是完整的双侧极限。
- C8，455–467 行。`iid` 从无噪单点开始逐次直积同一信道。`shannon` 的最大值有取得证据，两速率均等于它。`Below`、`Above` 分别为上极限严格小和下极限严格大。`good_codes` 与 `strict_code` 给出任意这些消息序列下的存在合适码、每个码成功率趋零。`simErr` 的两侧极限与原文一致。
- E3，44–78 行。`branchSeries` 是两个可见分支，使用向下取整后的位数。`bounded_example` 给出 S、β 的存在，`bounded_tests` 还量化每个满足条件的选择。两速率分别 R、S，并在同一序列上对每个固定 0<t≤T 得极限 R。有限 n>t 的直接和容量及 Γ 夹逼见 `branch_Dp` 与 `branch_Gamma`。
- E4，80–88 行。`rareSeries` 用真实 M=2^⌈nK⌉ 标签及非擦除概率 2^(−√t)。`diverging` 对每个趋于正无穷的序列证明零速率可逆和测试极限 K。有限长度界逐项只用 t_n>0，覆盖 t_n<n 和 t_n=o(n) 的例子。

## app_spectrum.tex

- P15，25–33 行。参数 λ>1 在命题前给出。`chance` 在先验与条件信道的联合质量上求和，零项不参与。`Tie` 对先验和每个输出的未归一化后验分别允许任意确定的并列顺序。`bestTest` 对全部输入先验取上确界。`two_tests` 对两统计量都给出乘法下界及 λ/m 的加法上界，并单列名次比的 (⌈λ⌉−1)/m。
- C11，63–74 行。`Priors` 是随块长任意变化的输入分布族。`below`、`above` 都使用严格事件，`lowSpec` 和 `highSpec` 取扩展实数域中的上确界和下确界，最后在两种情形都对先验序列取上确界。`information_spectra` 的四个等式没有字母表增长条件。与 P15 一致，参数 τ 表示按信道和先验指定的一套确定并列规则。
- 93–102 行。`supportSize` 只数正先验质量的输入。`exponentialSupport` 为 log d_n=O(n)，`mildSupport` 为 log h_{d_n}=o(n)。`cubic_bound`、`cubic_errors` 和 `harmonic_errors` 对应两种尺度。`coupled` 仅指定一个任意测度空间上的每块联合边缘，量化全部单块事件，不施加跨块独立或平稳性。`ae_log_gap` 对可数阈值应用可和尾界与 Borel–Cantelli 的第一方向，再取可数交。`same_prior_ae` 给出任意此类耦合上的几乎处处极限。`same_prior` 在取先验上确界前直接证明两谱端点相同。两项支撑增长条件仅用于此处固定先验的强化结论。

以上编号项目未发现需要削弱原文的步骤。交叉核对新增的两个对象等式和空决策状态补证在 `Information/RankCheck.lean`，已用 `scripts/check.sh` 实编。

## 补充核对开篇和核心定义

本节中 `Info.` 以后的名称按源码列出。

- P1。`OptimalLists` 先固定一个编码器，再量化全部自然数预算 L，每个 L 才选解码列表。另一方向的上界允许每枚共享种子取不同的编码和列表。采用 `firstMass` 在 `Fin M` 里按序号小于 2L 筛选，等于前 min(M,2L) 项质量之和，未排除并列或零概率消息。`four` 的六个输入是四点集的全部二元子集，每个选中的点质量恰为 1/2。`four_point_lists` 同时覆盖该信道和二元无噪信道。
- D2。`common t` 逐输出取目标质量与 t 倍模拟质量的较小值。`overlap` 先对输入作下确界，再在同一可模拟信道的全体选择上取上确界。`loss_game` 和 `worst_eq` 保证所需有限非空情形的最大值确实取得。`sim_mix` 和 `draw_sim` 允许先采一个共享的随机决策表，再处理任意输入。实际公式在 t>0 时与原文逐项对应。
- D6、D7。`Profile.increment` 是目标价值减背景价值。`MatrixTest` 只收非负且 N(F)≤1 的矩阵。信道实例 `Scale.Test` 允许改变状态集和动作集，实验实例 `Bayes.eval` 固定原状态集，只优化末端决策。补充分别通过自由选取输入对的 `Scale.times` 与同状态条件独立的 `Bayes.prod`。`Profile.sufficient` 在给定的同一 D 上量化全部问题。`Profile.radius` 先对同一 D 上的全体问题取绝对差上确界，再跨 D 取下确界。此处没有交换两层极值。
- T12 及 conclusion 83–85 行。`Block.column` 逐列计得 3ⁿ，`states` 为 6ⁿ。一个新增答案至多覆盖输入质量 2⁻ⁿ。`Block.step` 从最优 m+1 项表删去一列，得到上界，从最优 m 项表添一列得到下界，覆盖 m=0，并由 `Block.success` 连接到可用共享随机性的原决策。端点夹逼和最早越过目标的整数预算给出 `attainable_interval`，含 α=0 和 1。下界写为 2ⁿ≤M_n·2^(h_n)，即使 h_n>n 也与原式等价。正整数形式 `Block.interval_and_rate` 又把同一 M_n 连接到一阶等价和标定值。
- introduction 34–36 行。初稿索引把此处的颜色查询指向了 composition 45–64 行的三值合并查询。两者得分条件不同。本轮已新增并编译 `Information/RankColors.lean`。其中 `Rank.Colors.valid` 要求答案确属输入对且颜色与宣布的一致，`present` 要求该色在输入对内。双方提前知道颜色时 `informed` 逐对必胜。先发一位时 `late_failure` 用同一红点配不同蓝点的矛盾排除确定性零误差。`random_failure` 和 `any_randomness` 分别排除有限种子和任意概率空间上的可测随机表。后文合并查询的 11/12 保留在原适用范围。
- introduction 40、50–56 行。`Mark.toss_law` 由公平位产生均匀端点，`Mark.no_recovery` 排除所有输入均可恢复原对的随机后处理。`Mark.mark` 是均匀六对与公平标记的联合概率，`mark_eq` 和 `values` 给出标记相对成员命中减半、发送前归一单位 1/2 及四点信道和一比特的 1/2、5/12。`Mark.protocol` 以随机二元子集与一枚公平位为共享随机量，`counts` 和 `protocol_law` 对每个成员给 5/12，每个非成员给 1/12，合计误差 1/6，匹配 `bit_loss`。

## 二元对称信道与连接树附录

- measurement 775–781 行。`Rank.Bsc.channel` 是输入和输出位的联合质量，每个匹配对质量 (1/2+η)/2，每个失配对质量 (1/2−η)/2。`priors` 与 `per_letter` 使用真实支撑上的先后验概率，给出两种底二对数。`harmonic_mean` 量化两侧任意并列规则，极限为两项按匹配、失配概率的加权和。`fourth` 在 0<η≤1/4 时把均值减去 2η²/ln 2 的绝对值界为 40η⁴/ln 2，足以给出原文大 O。`constant_mean` 用 N=1 的实际名次得到恰为 η，`strict_gap` 和 `eventual_gap` 在 0<η≤1/16 说明共同调和序列可严格逊于此固定辅助，足以证明原文的存在性判断。
- app_observations 3–10 行。`Tables.exact_obstruction` 给出二选一。`RegularBridge.lean` 的 `polygon_regular` 用去重后的无向邻边为面，逐点通过邻居到边的单射核对度数 2。`simplex_regular` 用核心集合逐点删一，证明面不重复且每点属于 |C|−1 个面。两构造均有交集实际出现、极大性、面大小、连通及非空证据。`regular_of_no_join` 直接从没有连接树导出上述结构，未把正则性作为输入额外要求。面以集合计数，多个相同交集不会重复。


## capacity 259–260 行的单编码器复核

结论与原文一致。`Information/SavingLaw.lean` 给出了更强的逐信道、逐有限消息数、逐编码器结论。`Scale.law_tail` 把 L 的第 k 个尾概率识别为该信道在 2ᵏ 条均匀消息下的最优成功率，与 comparisons 273–282 行一致。`Scale.tail_positive` 使用任意固定输入和恒猜第一个消息的解码器，从 `pm_best` 得到该尾概率至少为 1/2ᵏ，因此每个有限整数阈值的尾概率均为正。

`Scale.no_single_encoder` 在任意正整数 M 和任意编码器 e 给定后选取 k>log₂ M。`G_bound` 保证实际名次 G≥1，从而 log₂(M/G)≤log₂ M，达到 k 的概率恰为零。`atRate A 1 e k` 中的 1 只去掉 `Z` 定义里的块长归一化，A 本身仍可取任何一块 Wₙ。两边比较的是同一个未归一化阈值处的尾事件，故两种分布不同。此论证不要求编码器对任何消息数最优，也不限制输入标签是否重复。复核仅阅读现有源码和日志，未改 Lean 文件。

