# 交叉检查与整合记录

## 范围与证据

依据唯一底本的标签和原句审核。每一项的专门类型见 types.tsv 或 extra-types.tsv 中相同编号。类型还会在审计日志保存表达式文本。初始清单保留原始未验收状态。以 coverage.tsv、extra.tsv 和本版本的复核记录为准。表中 PROVED 包括由多个定理分别证明同一项各分句的情形。对于适用范围更广的定理，相关设定均可直接代入，或者另有桥接定理。下面按复核对象区分作者自查与交叉检查。

| 检查对象 | 独立核对位置 |
|---|---|
| P1、D2、D6、D7、T12、开篇颜色、隐藏标记、二元对称信道、正则面桥接 | CrossChannels.md 和 Core.md |
| D1、L1、C1、L2、P2、T2、P3、P4、C9、调和误差尖锐性及增长字母表 | CrossCosts.md |
| T1、L10、T10 充分性 | CrossAgg.md |
| T3、T4、T5、P14 | CrossRates.md |
| D3、L3、C2、C3、D4、D5、L4、P5、E1、C4、P7、P8、L5、T7、C5、C10 | 下文逐项检查，另见 CrossCosts.md 的调和界部分 |
| T6、P6 | CrossRank.md 和下文 |
| P9、C6、P10、L6、E2、P11、L7、P12、T8、P13、L8、L9、L11、C8、E3、E4、P15、C11 | CrossChannels.md。C8 在 CrossEnds.md 另有证明者自查 |
| D8、T9、T11、T12 | CrossScale.md 和 Core.md |
| C7、T10 必要性、T11 | CrossEnds.md 和 Core.md |

### 猜测与聚合

D3 从实际行内排列定义。Rank.Law 记录已经去掉零点的有限概率空间，restrictLaw 从一般的非负概率向量进入该模型，obs、post、disintegrate 在实际像上给出同一个联合试验。Sorted.ord 是到全部秩位置的双射。要求非增，允许任何平局。C 的正负阶在期望之后取对数，零阶独立处理。increments 允许辅助长度和分布改变，一次选择的辅助独立于原试验。L3 中上界施加于每个后验的正支撑数，调和辅助按同一 N 采样，非零阶与零阶分别接到真实排序。满支撑及恒等缺陷在所有正概率行都必须成立，不能只要求平均。相关等号、严格性和有限最大值见 CrossCosts.md。

C2 中 pref 按相反顺序存前缀，不改变它区分的样本。链条在同一个联合样本与辅助整数上求秩比，同一中间项在相邻两个比值中出现。R_zero 显式还原空前缀的名次。chain_finite 仅依赖最后前缀的条件支撑上界，全部中间误差消去。chain_L1 和 chain_entropy 分别核验随机变量和期望。C3 以满支撑先验表示所有状态，experiment_recovery 的后验律相同指每个向量的总质量相同，同一向量的输出列可以有不同个数。supplies_of_same 从该律重建双向的输出核。

从辅助整数得到结论时，在同一 n 的试验内使用同一个整数。跨 n 的收敛通过每一项的误差均值表达，不要求把独立副本误作同一个样本。app_spectrum 单独讨论几乎处处收敛时才引入共同的概率空间。

### 回答表

D4、D5 的支撑由联合概率为正给出。Common 只要求由固定 K 生成每一支撑上的答案，Compatible 还要求在同一支撑上可反向生成。L4 的表字母为各题答案的依赖乘积。先给 K 的输出，按各题规则抽样得到整张表，反向从表读一个坐标。抽表不依赖所问的问题。P5 的 Independent 显式写出联合概率的两种分解。Coefficients 要求每个问题与每个答案的系数和为一，包括零概率答案。criteria 把相容、条件独立、两后验平方分数相同、系数存在串成双向等价。minimum 在相容性未知时也给可行最小化子。family_criterion 与 optimal_compatible 分别处理极值和所有极小化子。E1 另外核对 radius_triangle 的下界量化每一个补充，且实际两向核达到 1/10。all_overlaps 与 impossible 共同验证所有局部测试通过仍无相容表示。

T6 的 Join 取无向树且每个状态对应的诱导子图连通。全局连通、每边删除即断和逐状态连通是结构字段。join_iff_cuts 双向转到证明所用的切割条件。反例先由结构障碍推出，再构造一族相容于所有交集而整体不相容的实验。原文额外给出的无弦环或单纯形边界、等度、同余式、全体适当边缘均匀、倾斜与条件抽样、取整及双重计数、均匀等分、正有理向量和接近均匀均有独立入口。Polygon 用连通且每个顶点恰有两个不同邻点来刻画有限的无弦环，支撑不能含一个三点面。regular_of_no_join 从没有连接树推导正则结构。相同的面去重后再计数。

### 实验比较和独立分解

C4 的 Extension 限于论文给定的支撑延拓，Stable 量化任意重标和一次相同行的合并，Stable.group 处理多步。boundary_choice 给两个全局选项并证明逆向。C10 的边界测试保留 P6 的内部稀释参数和其他条件。probe_recover 先从半探针恢复每个坐标，finite_boundary 对全部坐标的蕴涵作充要判定，boundary_test 直接给存在唯一参数。

P7 用正比例方向计非零列。directionsLe 对每个实验分别界定代表数，finite_test 的非负整数指标总和严格为 2m−1。P8 将更细输出投影为较粗输出，等价于保留旧观测并附加观测。condRatio 分别把细核和先验混合细核除以对应的粗核，再相除。正先验、正联合质量时分母为正，其他项有零权。state_slope 使用从右侧求导，conditional_slope 只在正先验支撑上加权。conditional_chain 允许任意再一次细化。

L5 是同一 K 与两实验的条件独立乘积的双向等价。branch_cancellation 要求在每个正列支撑上双向可模拟。T7 的 allFactors 只对支配 A 的 D 要求存在。uniqueFactors 对任意两个已存在的补充要求互模拟，允许空因子集。uniqueExist 才同时要求存在。正列在全状态上严格为正。merged 先去掉零列、合并正比例列。forest_iff 以移除已访问顶点的路径给出二部图无简单环与分支映射条件的等价。stars_join 是任选中心的构造证明，forest_compatible 是独立填充实验的另一证明。cancelsEq 和 cancelsOrder 量化相同状态空间的所有实验，最后的严格反例同时否定 B 和 C 两个方向的比较，并明确否定乘积的逆方向。isJ 和 hasInverse 分别是状态相关擦除与乘积为统一擦除的存在条件，后者参数在 (0,1]。C5 的 multiplication 为商类之间的序同构，division 对每个逆类代表给补充上集及零半径，division_law 保留两个消去假设。

## 核对中已修正的差异

* 开篇后公布颜色与后文三值合并是不同试验。前者改为 Rank.Colors 的合法颜色和点查询，不将后者的 11/12 移用于开篇。
* T8 的类可能不在互模拟下饱和。tag_product_eq 与 untagged_closed 给出原乘积和闭性条件的严格等式。L8 另有 window_values_all，去掉不必要的非空行假设。
* 仅有对全体序列定义的保序函数不足以覆盖 T9 的子类。interval_domain 和 domain_measure 补上子类陈述。
* 预测误差的早期文字提要倒置了外层运算，现按 Prediction.E 校正。公式本身没有改动。
* 部分先行证明采用有限平均、极小极大或分支映射，之后另补连续旋转、最近点、指定连接树和原模约束构造。保留两条证明路线以便比对。

这些是形式化与登记时的订正，未发现需要改变稿件原命题的反例。E1 至 E4 及其他否定性例子属于原稿要建立的结论。

## 展示公式与补充路线

* T1 的 M018–020。另读 ScaleResidual、ScaleRegion、ScaleSeparation。可行集合用同一模拟矩阵和从全状态直接随机回答的矩阵构成，region_iff 验证后一矩阵可以是任意行随机核。cost 先逐坐标取正部再平方求和。path_deriv 取整条直线的导数，包括坐标等于零的情况，导数符号只需可行线段。joint_witness 保持极小点、正部和归一化律三者一致，严格差额与原文分子、分母一致，最后用发送者最优猜测概率严格为正得矛盾。与正文前半段的博弈路线相互独立。
* P7 的 M127。另读 RankRootLaw、RankRootMoments、RankRootIntegral。所取列先由 merge_sum 还原为同方向原始列的逐项和。辅助正先验仅作方向索引。单项式对零幂可直接省略，非零列的根向量有正的一范数。law 是实向量空间上有限个带权 Dirac 测度之和，质量通常没有归一到一。hell_moment 使用这个测度直接积分，随后逐次升阶得到所有低阶矩，再取任意投影。combined_support 用两边方向上限相加，gamma_equal 为每个点给出相同质量，column_formula 与 merged_from_grid 还原同一张合并矩阵，允许列的置换。
* L10 的原文抽样。另有三个 Retained 文件。先在所有等势子集的类型上取均匀概率，再对所有层作乘积。acceptance 对任意固定解码字成立，clash 在固定输出下令两项候选同时落入各自的子集。lower_point 在右边使用首个接受的真解码器，在左边为方便估计还扣除了较晚层干扰，故仍是下界。construction 一次选定逐层最优的码，证明存在一个不依赖消息和输出的固定子集组，其成功率达到至少平均值。
