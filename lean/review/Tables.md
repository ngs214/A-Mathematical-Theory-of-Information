# 同状态实验与相容性

模块名均以 Information.Tables 开头，声明位于 Info.Tables。作者自检如下，统一审计应另附类型、依赖与独立复核。实验使用 Info.Channel 的随机核数据类型，比较关系采用 Supplies，禁止输入编码。support p z 由 p(x,z)>0 决定。对不要求的行任取延拓，不检查延拓之间的关系。非空支持保证可选用相应任一行作延拓。K 只索引 x，因此 U-X-Z 构造上成立。

|原文 composition.tex|Lean 声明|语义核对|
|---|---|---|
|75–119 D4、L4|support, Common, Supplies, Feasible, independently, marginal, feasible_nonempty, reduction|任意有限问题集，依赖型乘积 Table Y 允许每个问题字母表不同。每个解码器可随机化，按输出先独立生成表，反向读取。生成表的核仅依赖 U。|
|124–159 D5|Least, Compatible, Admits, Compatible.least, compatible_table|同状态双向随机核，逐支持集。存在量词涵盖任意有限表征字母表。|
|161–230 P5|posterior_loss, posterior_equal, reconstruct, criteria, coeff_feasible, score_bound, family_criterion, optimal_compatible, minimum|按 p(x,z) 加权，分母为零时乘权为零。Independent 表示同一联合分布分解成 p(x,z)W(y given x)D(t given y,z)。四项等价。未用 y 从任意表改第 z 坐标后作兜底值。minimum 对不相容情形亦存在，用全表的有限乘积单纯形、线性闭约束、score_cont 的零事件夹逼。最小值等于指定值 iff 存在相容表，所有最小化子相容且 least。|
|234–300 T6 正向|everywhere, two_questions, overlap, coupling, paste, merge, Join, join_iff_cuts, join_compatibility, all_tests|Tree 是无向连通图，删除任何边后两端不连通。Join 为逐状态诱导子图可沿边通达，用 Route 定义。非递归树定义。另证等价删边条件，连接通过保持联合分布的反向核拼接，空交也允许。|
|T6 逆向及 app_observations.tex 1–64|local_global, no_tree, obstruction, bad_core, bad_simplicial, simplex, alternate_of_conformal, cycleObstruction, faceObstruction, counter_fails, near_uniform|所有正式结论已由独立路径证明。非共形时取最小缺失单纯形，换主元的置换保证每个适当边缘一致。共形时用极小不可约核心和分离集，选择一条边及绕开该边的另一条路，排除包含此边和路径上第三点的问题，令路径上普通问题的余数相同，而含指定边的问题两端错开一。每个符号另加独立二值坐标，使同一实验的行均不同。统一使用全状态的函数空间乘二值函数空间作输出字母表，无须对不同大小字母表另作等分。no_tree 先固定一个有限字母表，再对任意正误差给出严格正有理公共向量、逐行置换、重叠相容但全局不可行的反例。另有与原附录逐式对应的推导，见下文。|

logs/ 下按模块同名保存检查日志。


## E1 三角形（composition.tex 400–447）

Information.TablesTriangle、TablesTriBound、TablesTriRadius、TablesTriOverlap 四个模块使用 Info.Triangle 命名空间。用 Fin 3 的 0、1、2 对应原文 1、2、3，第一观察 A 是遗漏的点，第二观察 Q 仅在遗漏 1（原 2）时披露是否原 3。两个测试 G、H 分别以答案为真的二值标签记入原先验加权收益矩阵。binary 将真正的最优 Bayes.value 推为逐列最大值。desired 和 gains 对 J 及任意独立补充 D 求两增量，triangle_TV、lower 给出两测试迫使的界。forward、backwards 为保留第一观察的两个随机核，reverse_weights 验证反向两个显式向量等于原文加权平均，forward_error、backward_error、forward_row、backward_row 算出条件与总误差。upper、radius_triangle 接回 Bayes.radius 原定义。all_overlaps 核对全部局部比较，impossible 证没有相容表征。

## 附录 app_observations 1–63

原附录的另一套直接推导使用 Info.Tables.RegularFaces。Faces、RegularBridge 中的 exact_obstruction、regular_of_no_join 将无连接树转化为等度、等面大小的连通面族。TablesAnswers、TablesTranslate、TablesLevel 将原文字符串扩展到全体状态，支持集外严格固定为零。每个字母为 ZMod d 和 ZMod 2 的直积，level_bij 证明其与原文 0 至 2d−1 的双射，level_mod 核对整数余数。约束只针对该问题所含的面，contains 确认问题与核心之交此时就是该面。extend 给出每个部分回答到整行回答的补全。以两个指定回答之差平移任意回答，得到投影纤维间的双射，从而 uniform_overlap 对任何重叠给出均匀的约束边缘。投影中未含任何面时，small_valid 确认只剩支持外补零条件。

TablesTilt 在式中完全保留原稿分子和归一化因子，分别证明坐标、投影、倾斜和回复核。一切 r>1 都允许。TablesFloor 由双向模拟的耦合核选择每问题的一个合法回答，取得列因子，在核心上沿连通路径传播正性。floor_sum 逐面把对数的整部化成整数平移，balance 逐状态和逐面作双重计数，impossible 排除任何相容实验。该证明也允许支持为空的问题，因其原行不受约束而以均匀律延拓。

TablesLevels 证明切换第二位正是原文的加 d 模 2d，逐行互异和每级数量。split 接入 RankCopies 的 uniform_levels。对任一有定义行的问题，原答案数为 2d 的倍数且可选任一公共整倍数 M。无支持的问题无行需要拆分的数值断言。levels_close 选择一个有理 r>1 使全部分级概率同时逼近 1/M。全文 T6 的所有状态行上包括任意延拓的结论仍由上文 no_tree 给出。
