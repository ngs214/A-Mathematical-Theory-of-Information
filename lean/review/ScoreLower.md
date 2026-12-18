# T10 的必要性和随机分支

Info.Scale.Score.one_insufficient 对任意固定正实 r、每个 n 各自的有限状态与有限非空行动集、各自的任意实收益矩阵，构造一个新信道序列。每个 n 单独精确同分，同时对所有有限非负 s 排除与 ref s 的 FirstEquiv。矩阵可直接吸收先验，允许有负值，也没有使用跨 n 一致有界假设。

Info.Scale.visible 的输入是各分支输入的依赖乘积，输出是依赖和。独立按 μ 选择输入分量，观察者获得分支编号和该支输出。visible_gain 逐项展开，visible_value 通过同时装入全部最优编码器和解码器证明两个方向，允许零权分支。visible_pm、visible_mass、visible_prob 依次转到每个消息数的成功率、整条质量函数和任意事件概率。random_value 为二分支特化。

ref_mono 保证再加一分支可以精确插值中间得分，blend_exists 也覆盖端点同分情形。odd_force 用 sharp_iff 证明任意候选率必须等于 r。outer_lower 给出与权重无关的有限下界，使用低阈值 r/2 和内部辅助阈值 7r/4，后者保证取整后最终大于 3r/2。outer_limit 证明与文中相同的开区间外概率趋于一。alternate_irreversible 用偶子列与 concentration 判据排除 r。

三个模块分别经过 scripts/check.sh 校验。进一步独立复核和干净重建由汇总方负责。
