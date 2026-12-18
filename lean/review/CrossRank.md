# P6 和 T6 语义交叉核对

## P6

核对稿 observations.tex 59–100、app_observations.tex 65–164，和本项目 Profiles、AggBoundary、AggErasure、AggExpansion、AggSignature、AggMonotone、AggRepresentation、AggDilution 各文件。Info.Bayes.Exp X 允许任意有限非空观察字母表，乘积共享同一行下标。Info.Obs.Score 的字段恰为全域 [0,1]、互模拟不变、独立乘积及 1/2 校准。Dilution 固定单个 q，蕴含号的前件只在原分数相等时触发，未把全混合仿射或连续性塞进前提。Mix 通过不交和输出保留选择标签。单一退化问题只出现于 X 为空时，正文固定 r≥2，形式化的 [Nonempty X] 足够并覆盖正文。Local 使用右极限 little-o，确实是先做 U_s 乘积再稀释。sig_iff 以可逆后处理刻画非退化列的齐次测试族，用于在证明过程中代换等价实验。

Param 的概率向量为允许零权的 Info.Law，states 另外保存准入集合，contains 与 two 分别要求包含支撑及至少两点。gated 在缺任一被保留状态时给零，其余按全体状态求幂乘积。实数零次幂按一处理，等同只乘正权坐标。single_dilution 的 ∃! 作用于整个 Param，覆盖向量和集合的共同唯一性。Param.score 对任一允许参数反向建立全部校准条件，criterion 同时给出附录四条件等价，Param.monotone 的方向为后处理使重叠不减。没有发现量词或方向偏差。

## T6

核对稿 composition.tex 272–304、app_observations.tex 1–63，和 Tables、TablesTree、TablesPaste、TablesJoin、TablesObstruct、TablesCounter、TablesConverse。Tables.Equivalent S 使用同一随机后处理核对 S 全部状态同时成立。Admits 的公共表示字母表为外层存在量词，Compatible 对所有问题逐一要求双向供应。Join 以无向树和每状态出现场所的连通性定义，Tree 的删边后桥条件与无圈等价。join_compatibility 对给定树只需边测试，local_global 外层量化任意有限依赖字母表和所有问题实验，非同字母表特例。正文非空支撑覆盖非空状态集时得到 [Nonempty Z]，定理允许更多一般支撑及相同支撑重复。未对实验增加正性假设。

反向 no_tree 中先按原支撑选同一个有限字母表 U，再对任意 ε>0 给出严格正有理 q 和族 W。对每个问题和每个状态分别给出 q 的坐标置换，每个问题在全状态集上的行向量映射单射，所有成对重叠均互模拟，但不存在公共兼容表示。接近均匀以各坐标绝对差 < ε 表示，字母表独立于 ε，因此给出固定有限维里的任意精度。反证使用对数下取整后的模条件，前向按树切边递归拼合。没有发现要求降格或把局部一致性当成全局兼容的循环。
