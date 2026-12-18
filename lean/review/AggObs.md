# 观测章节 P6、C4、C10 和边界相关未编号断言

* 同一状态集 X 上采用 Bayes.Exp。输出类型随实验而变，允许零列。信道比较使用 Tables.Supplies Set.univ，把后处理放在状态量词外。P6 的 [Nonempty X] 对应状态数正整数，未预设至少两状态。校准本身会排除单状态情形。
* P6 为 Info.Obs.single_dilution。F 取值闭区间、Blackwell 不变性、同状态独立积乘性、半擦除校准封装在 Score。Dilution 的 q 固定，量词覆盖任意两实验。criterion 还形式化了附录四条件等价，Local 使用真实的右侧小 o。Param.score 与 Param.affine 给出了每对允许参数满足假设且仿射的反向存在性。Param.monotone 从非负列的加权几何平均超可加性推出任意后处理的单调方向。
* 从校准到参数恢复的证明包含 AggSignature 至 AggRepresentation 各模块。sig_iff 将私有披露列为零的一次齐次测试族与完整 Blackwell 等价关联，证明采用正先验的后验分布及去除线性项。Valid 表示可写为正实数倍实验签名的对象，Score.unique 保证 H 与选择无关。任意非负列可用补齐披露实现。Valid.add、Valid.smul、op_sig、Score.H_op 与 Local.sum 覆盖所有有限列族。calibrated 使用二进有理界逼近，不要求连续性。Local.expansion 由右导数和小 o 得到，Local.unit_increment 比较单位列，exchange 交换积中的相同项，Local.increment 在零坐标也合法，用实数零逆等于零。Score.factor_power 来自局部上界的对数同态。Score.two 用披露列排除了单元素状态限制集合。param_unique 只使用每个状态的两次试验。
* C4 为 Info.Obs.boundary_choice。Stable 只要求同时重标和一次合并两个相同行。Stable.group 通过有限归纳推出任意满射，包括合并其余各行的零权测试。参数选择允许单元素支持。on_support 计算第一种选择。positive_limit 对任意滤子给出严格正权逼近边界时的第二种选择。Info.Triangle.triangle_limits 与 triangle_gates 按正文验证两个方向极限及全状态门控值。
* C10 为 Info.Obs.boundary_test，在 P6 真实前提下返回唯一参数和有限判据。probe_recover 与 finite_boundary 也可独立用于任意已知表征。transitive_score 的假设是任意两状态间存在保持全部实验得分的置换，因而涵盖任意传递群。结论包括等权、全状态以及积开根的公式。
* 检查入口为 Information.AggChoice 与 Information.AggTriangle。所有上述模块均已用 scripts/check.sh 分别编译。本文档为作者侧语义记录，独立复核和干净重建由汇总方负责。
