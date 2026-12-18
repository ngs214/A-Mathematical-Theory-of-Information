# T9、T11、T12 独立语义复核

复核依据为本次投稿解压稿及本次新工程 Lean 源码。声明以下均省略 Info 前缀。

## T9

capacity 14–30、37–61 对照 First、RateCuts、Rates、Concentration、Complete。First 中 d 是正整数序列，子线性取以二为底的对数除以块长，tag 按共享种子模拟，误差为 loss 1。First A B 指 A 替换 B。Domain.Obj 的 ≤ 与 First 反向，因此实值函数保序与原文一致。Ctx 和 Csim 用可靠方案子类型的扩展实数限下确界与限上确界。Domain 只要求包含全部非负有限参照且类内 Csim 非正无穷，lo、hi 先证明两个速率均有实数原像，再在实数上做区间。Domain.interval 和 Domain.scalar_first 分开核对全部五条、校准唯一性与值域。第一条量化一切实值完整函数，第五条才要求校准。first_concentrate 另以任意 SeriesChan、R≥0 陈述，未附加有限类假设，concentrates 为任意正误差阈的双侧事件概率趋零。n=0 是多余首项，liminf、limsup、Tendsto 均不受影响。

## T11

capacity 332–350 对照 Moments、Ends、OptimalOffset、Criterion、RankMoving。curve 先固定 t 再取每个 n 的编码器最优值，编码器定义域是 Fin (words K n)，无单射限制。lower_end 与 upper_end 用真实函数 liminf、limsup，负号在 lower_end 内层，外层 t 走实数 atTop。clip_spec 由非负速率与 K 有限证明截断回实数合法，包括模拟速率正无穷。criterion 中 T 取实数集合，正性与向上无界按原条件量化，R 可为零，严格小于 K。Orders 在 n≤t 的取值通过 Lean 的总除法扩展，tests_iff_orders 只在最终 n>t 时使用 moving。nearOptimal 的差是逐 n 最优目标减去编码器目标，codeConcentrates 使用编码器联合律，且结论对 T 中任意一个固定 t、任意近优编码器序列成立。没有改换两层极限的顺序。

## T12

conclusion 69–75 对照 Cover、Interval、FirstInterval。S 是所有回答列表中覆盖的实际输入比例的上确界，best 保证取得，列表允许重复。attainable_interval 保留 h_n 非负整数、趋于无穷和 h_n/n→0，保留闭区间端点 α=0,1。下界写成 2^n≤M_n·2^(h_n)，与实数指数下界等价，允许早期 h_n>n，且逐 n 要求 M_n 正。interval_strong 中截断自然数减法给出的界足以推出该下界。编号结论未发现缺漏。

conclusion 91–95 后续说明中，Block.interval_and_rate 的末段对所有序列上定义的保序函数作断言。T9 的类内函数只在 Domain.Obj 上定义，不能直接按类型代入。可用 Block.equivalent 加 Domain 的校准、保序性在类内补出该推论。

复核后已用 ScaleCross.lean 的 Block.interval_domain 和 Block.domain_measure 补齐这一类内版本。
