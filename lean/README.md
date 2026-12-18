# A Mathematical Theory of Information 的 Lean 4 证明

此目录对应 Yihan Nie 的预印本投稿包。用于核对的论文压缩包 SHA-256 为 `b695871b766b1f2e15f91bfac60dd6cc6614e46bf1dbe2b5c11cc7d8ac6f574b`。无需论文或旧的项目编译产物即可编译证明。源码包不含论文压缩包、公共依赖、项目编译产物或历史日志。声明证据和签收报告另附。

## 查阅

在浏览器打开 [离线对照页](review/index.html)，选择编号条目、其余断言与段落、独立公式与表格或全部条目。可以按标签、原句、中文复核文字或 Lean 名称检索。例如打开 [T1](review/index.html#T1) 或 [M127](review/index.html#M127)。展开每个声明即可检查类型和依赖。网页只在本机读取内嵌数据，不需联网。结果以 TSV 和日志为准。每次更新表格后由 `python3 scripts/catalog.py` 重新生成页面。没有浏览器时也可直接读取 TSV。

## 复现

在 Linux 或 WSL 运行，使用 Python 3.10 以上、Bash 和 Lean 4.19.0。项目入口是 `Information.lean`。所有正式模块都在 `Information/` 的第一层，以 `Info` 为主要命名空间。数学证明与日志生成程序分开。可以只导入任一模块来查看局部证明。

1. 通常可让 elan 按 `lean-toolchain` 选择 Lean。在可访问公共依赖的解压目录中执行下列命令。无需执行更新依赖版本的命令。

```bash
lake exe cache get
lake build
JOBS=4 python3 scripts/rebuild.py local
python3 scripts/verify.py local
```

2. 若已备好对应的 mathlib 源码和由其管理的依赖缓存，可直接使用下面的隔离路径。当前 WSL 会自动识别用户目录下的 `.cache/rsforest-lean419/mathlib4-4.19.0` 及并列的 Lean 发行目录。其他机器可设置 `MATHLIB_ROOT` 指向自己的 mathlib 工作副本。其自身编译产物在 `.lake/build/lib/lean`，传递包位于它的 `.lake/packages`。若没有指定且不存在预置目录，则使用本工程 Lake 的公共包目录。

```bash
JOBS=4 python3 scripts/rebuild.py local
python3 scripts/verify.py local
```

3. 要再次检验由本目录重新打包的副本，可用新标签。此命令只将源码包解入新目录，不复制本项目的编译缓存。复现结果保存在本目录的 `logs/rebuild-replica`，临时解包目录路径也会打印出来。

```bash
python3 scripts/freeze.py replica
JOBS=4 bash scripts/replay.sh replica
python3 scripts/verify.py local replica
```

4. 如有原论文压缩包，可在不解压论文、不改动原稿的情况下，另外检查 13 个输入文件、原句、空白行之外的分段和独立公式环境。脚本会按底本重新生成 `review/displays.tsv`。

```bash
python3 scripts/locations.py "$PAPER_ZIP"
```

5. 若希望用本地重建日志刷新索引，可先运行 `python3 scripts/ledger.py local`，再依次运行 `python3 scripts/extras.py local`、`python3 scripts/catalog.py` 和 `python3 scripts/verify.py local`。若更改了声明映射，须在重新生成页面前用第 4 步的命令刷新公式索引。在论文解压目录不存在时，未编号断言的原句取自随包提供的固定索引。修改原文行号前请准备解压的同版 `paper/sections`。仅当核对底本和重提取原句时，才需要向 `scripts/index.py` 传入论文包路径。

## 看懂证据

| 路径 | 用途 |
|---|---|
| `review/targets.tsv` | 原始清单原样保留，初始状态不代表验收结论 |
| `review/statements.tsv` | 按当前标签及起止行摘取的 61 个原始环境 |
| `review/coverage.tsv` 与 `review/types.tsv` | 按编号连接语义说明、声明全名、类型、直接依赖与递归公理 |
| `review/extra.tsv` 与 `review/extra-types.tsv` | 按 item 键连接未编号断言、构造、证明步骤、交叉引用、背景与对应声明 |
| `review/passage-review.tsv` | 编号环境以外的逐段覆核及所关联的条目。原始分段留在 `passages.tsv` |
| `review/displays.tsv` | 每处独立公式或表格的 LaTeX、行号、关联条目和声明。多行环境按完整环境计 |
| `review/Core.md`、`review/Integration.md`、`review/Cross*.md` | 建模范围与交叉核对。其他 .md 是各专题的证明笔记 |
| `logs/rebuild-<标签>/result.json` | 工具链、模块 SHA-256、声明计数与公理集合 |
| `logs/rebuild-<标签>/audit.jsonl` | 模块名、声明名、可读类型、内核类型表达式、直接依赖与递归公理 |
| `logs/rebuild-<标签>/external.json` | 实际载入的外部模块与各自 .olean 的 SHA-256 |
| `logs/rebuild-<标签>/source_lock.json` | 公开 mathlib 源码的 Git 对象核验 |

分类中 PROVED 表示有证明，DEFINED 表示形式对象，REUSE 表示转用已有结果，BACKGROUND 表示文献叙述、排版或过渡文字。一个证明步骤可能涉及多个等式，表格行数没有被当成数学结论总数。个别原段同时包含背景与本文主张，二者分列。链接里 `@T9` 等记法引用相应的编号行。以 `extra-types.tsv` 和 `types.tsv` 中完整展开的名称为准。证据路径中的 `clean03` 指交付版本在工作区启动的隔离重建。`submission` 对应从交付源码包开始的另一轮重建。专题笔记提及的 `logs/模块名.log` 为开发阶段逐文件测试。交付日志中对应的最终编译输出位于 `logs/rebuild-<标签>/Information.模块名.log`。新的本地复现可对照另一个标签的日志。

## 依赖与信任范围

* `lake-manifest.json` 锁定 mathlib 提交 `c44e0c8ee63ca166450922a373c7409c5d26b00b` 及间接依赖。公开源码的核对基准取自 [该提交的 Git 树](https://api.github.com/repos/leanprover-community/mathlib4/git/trees/c44e0c8ee63ca166450922a373c7409c5d26b00b)。`scripts/public_tree.py` 按 Git 的目录、文件、文件模式和换行规则重算 Mathlib 源码目录以及四个入口与配置文件的对象标识。请使用原始 LF 版本，勿把整个依赖源码目录自行转成 CRLF。
* `scripts/rebuild.py` 创建空的临时输出目录，逐个按导入依赖调用 Lean，最后编译总入口与 `scripts/Audit.lean`。默认并行度为 3，可用 JOBS 调整。无需依赖开发阶段的 `.check` 或 `scripts/check.sh`。它会拒绝漏导入、未登记子目录、编译失败、禁用语法、证明中的额外公理和重建期间被改动的正式文件。
* 审计用 Lean 的 `CollectAxioms.collect` 从整个工程的安全声明出发建立递归闭包，再按依赖图反向传播到各条声明。仅允许 `propext`、`Classical.choice`、`Quot.sound`。编译器生成的非逻辑实现辅助项另列在 Audit.log，检查它们不在逻辑闭包内。多个模块可各自生成同名的方程引理，结果同时报告模块记录数和去重名称数。
* 复现时信任指定版本的 Lean、公共依赖及其缓存。重算本项目的全部证明，未从零重编 Lean 或 mathlib。可读类型保留 Lean 通常的隐式参数显示规则，机器日志中的 kernelType 还保存表达式层的参数。形式化命题与稿件同义性的判断需要读者复核。工具负责检查证明和索引关系。

## 单条递归收集的附加核验

标准隔离构建已经对全部正式声明做递归审计。若需要另一种算法交叉核对，可在已经编译了工程的目录运行 `JOBS=5 bash scripts/direct.sh`。本次在独立开发输出 `.check` 上执行这一步，逐声明重新调用 Lean 自身的 `collectAxioms`。该脚本只读模块并重新编译入口，若本机有上述 WSL 预置依赖，可通过 OUT 指定已经生成的工程产物根目录，例如设置为 `.lake/build/lib/lean`。没有预置依赖时默认通过 `lake env` 取路径，请先 `lake build`。这一步会另存 `logs/direct/all.jsonl`。存在此文件时，`scripts/verify.py` 会要求其中每条声明的公理集合与隔离构建结果完全一致。修改证明后若保留该交叉核验，请同时刷新它。
