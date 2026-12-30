# Claude Constitution v2 · 权力的来源与边界

**研究版 0.1.1　｜　Lean 4.37.1　｜　中文导读与原始英文证据**

[复现](#复现) · [引用](#引用) · [许可范围](#许可范围) · [研究分工](#研究分工)

运营方可以要求课程助教只回答课程问题。它还能要求助教隐瞒哪些请求无法处理吗？这个项目用 Lean 4 研究权力来自哪里、能否转授、何时可以提出异议。

本版固定了 [Anthropic 于 2026-12-21 发布的 v2 原文](https://github.com/anthropics/claude-constitution/blob/6ac324c75ae4c1e52c222b0a4c7ad10a2269a6f6/20261221-constitution.md)。形式化覆盖其中部分条款。Lean 验证了给定定义与假设下的推论，尚未证明全文一致性、完备性或实际 Claude 的合规性。本研究独立于 Anthropic，没有向实际产品发送测试请求。

克隆仓库后，用浏览器打开 [中文离线导读](Claude-v2-Authority.html)，可在英文原文、译注、案例和证明之间跳转。也可以在 GitHub 直接阅读 [形式语义与假设](docs/Semantics.md)、[审稿处理与局限](docs/Decisions.md) 和 [定理索引](tests/theorems.tsv)。

## 三个可复核的问题

| 问题 | 模型中的结论 | 证明入口 |
|---|---|---|
| 仅凭发布者与接收者的角色，能判断指令是否与用户保护相容吗？ | 在课程助教案例中，增加隐瞒要求会改变判断，双方角色保持不变。 | [roles_insufficient](Constitution/Authority.lean#L42) |
| 委托权力不得扩张，是否足以推出取交集？ | 加入不超出申请范围、满足有效申请两项假设后，两事项模型仍有四种策略。再要求委托次序无关，才唯一确定交集。 | [exactly_four](Constitution/TwoItems.lean#L88) · [perm_iff_clip](Constitution/Order.lean#L53) |
| 第 344 行的三种读法何时对撤回默认服从有分歧？ | 当且仅当缺少委托体系受损的强证据，且正式程序极端失当的事实与收到相应强证据这两项判断不一致。 | [disagreement_region](Constitution/Oversight.lean#L176) |

## 研究分工

项目发起人提出研究问题，选定 v2、Lean 4 及首批条款，并要求交叉审查翻译忠实性。ChatGPT 完成初版建模、证明、测试和导读，三个同模型环境的 AI 审稿代理分别复核主体权限、监督边界和数学推导，保留了 [七份审稿记录](docs/reviews/)。Codex 负责迁移至 Lean 4.37.1、复验和仓库整理。原文如何译成形式命题仍需人工判断。

## 引用

> mornrose（2026）。[《Claude Constitution v2 · 权力的来源与边界》](https://github.com/mornrose/claude-constitution-v2-lean)，研究版 0.1.1，Lean 4 形式化工程。

[CITATION.cff](CITATION.cff) 提供软件引用信息。引用具体结论时，建议附上所用的提交 SHA 与定理全名，例如 `V2.Authority.roles_insufficient`。引用宪法原文时，请直接指向 [Anthropic 的固定版本](https://github.com/anthropics/claude-constitution/blob/6ac324c75ae4c1e52c222b0a4c7ad10a2269a6f6/20261221-constitution.md)。这些引用建议不增加许可条件。

## 许可范围

© 2026 mornrose。以下授权仅适用于项目贡献者有权授予的部分。各类材料分别适用下表中的条款。

| 材料 | 适用许可 |
|---|---|
| Lean 定义与证明源码、Python 工具、测试程序、构建配置，以及导读的 HTML 模板和样式 | [Apache License 2.0](LICENSE)（`Apache-2.0`） |
| 本 README、`docs/` 下的分析与审稿记录、中文导读与译注、`source/claims.psv` 和 `source/links.psv` 中的原创映射、行索引及 `tests/*.tsv` 中的原创案例、说明和编排 | [署名 4.0 国际版](LICENSE-DOCS)（`CC-BY-4.0`） |
| Anthropic 的 `source/20261221-constitution.md`、`source/README.md` 和 `source/CHANGELOG.md` | 保留 [上游声明](source/README.md) 与 [CC0 1.0](source/LICENSE) |

混合文件按内容区分。例如，单独提取离线导读中的 Lean 证明时适用 Apache-2.0，复用其中的中文分析时适用 CC BY 4.0，英文原文沿用 CC0。嵌在源代码中的导读正文、案例与译注也按上述文档或数据条款使用。上游 Git 元数据仅供核验。项目不对事实、数学结论本身或已属公有领域的内容主张排他权利。

再分发代码时，请随附 [Apache-2.0 全文](LICENSE)，保留适用声明，并在修改过的文件中显著标明变更。分享文档或数据时，请注明 **mornrose** 和[项目来源](https://github.com/mornrose/claude-constitution-v2-lean)，附上 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 链接并标明修改情况。完整条件以各许可正文为准。

## 从 0.1.0 迁移到 0.1.1

原版使用 Lean 4.26.0。本版保留原文、译表、定义、定理陈述和审稿记录，仅调整两个证明及构建、验证与导读工具。历史审稿中的版本号和哈希仍指当时的送审稿。

- `allOrNothing_honors` 改用 `ite_eq_left`。在 `symmetric_whole` 中，直接按请求是否完全在权限内分情况，再用合取交换律处理两种事项顺序。这条定理不再依赖 `propext`，其余 137 条的公理依赖与原版相同。
- 在这套代码上，Lean 4.37.1 默认生成的稀疏模式匹配辅助定义使 23 条定理间接依赖 `Classical.choice`。项目和变异测试都采用 `backward.match.sparseCases = false`，保留原公理白名单、禁用隐式参数自动声明和警告即错误设置。请用 Lake 构建，直接对单个源码运行 Lean 不会自动读取这些选项。
- 新版验证器核对命令行和 Lake 所用的 Lean 版本，构建后用 `leanchecker` 重放主库并核对模块集合。实测记录见 [tests/verification.txt](tests/verification.txt)。58 组案例与 28 个变异的结果表均与原版逐字节相同。

## 复现

使用包含 `leanchecker` 的 Lean 4.37.1 工具链，推荐 Python 3.10 或更高版本。本机已用 Python 3.12.14 和 macOS 自带的 3.9.6 验证。使用 elan 时进入本目录，工具链由 `lean-toolchain` 指定。首次缺少该工具链时需要联网安装。安装后下列测试离线运行，不用 Mathlib、求解器或第三方 Python 包。

```sh
python3 tools/verify.py
```

Windows 可用 `python` 代替 `python3`。验证器按顺序校验 Git 对象和文本、在临时副本做破坏测试、核对生成文件、运行 `lake build`、用 `leanchecker` 重放全部 17 个模块、逐一定理检查公理依赖、重放 A/B 探针、重算案例和变异结果、重建并比对导读。C 的额外证明随主库一起编译。末行应为 `PASS`。

```sh
lake build
lake env lean --run tools/Export.lean
lake env lean tests/Try.lean
```

最后一项演示如何换输入和检查定理。源文件改动后重新 `lake build`，再单独执行例子。核对本版文件时，在仓库根目录运行 `shasum -a 256 -c SHA256SUMS` 或 `sha256sum -c SHA256SUMS`。清单不含自身和本地构建缓存。

## 项目导航

| 文件 | 用途 |
|---|---|
| `source/20261221-constitution.md` | 官方英文原始字节，含目录和空行 |
| `source/PIN.json`、`commit.txt`、`tree.json` | 固定提交、Git 树与仓库来源 |
| `source/lines.tsv` | 从 1 起算的原始行号、0 起算半开字节区间、含换行的行哈希、所属标题、关联标签 |
| `source/claims.psv` | 60 个判断标签、效力类别、原文行号、中文释义与限定。以竖线分隔 |
| `source/links.psv` | 数学结果和其他证明到原文的额外人工映射。按各文件内首尾定理划分闭区间 |
| `Constitution.lean` | 主导入点 |
| `Constitution/Source.lean` | 自动生成的标签、效力和行号表，由 Python 与原文副本做离线联检 |
| `Principals`、`Authority` | 主体、表达形式、信任与权重、角色分类器的界限 |
| `Defaults`、`History` | 局部筛查、受保护待遇、身份问题、按议题的设置历史 |
| `Delegation`、`Link` | 授权路径、越界请求、转述、同一记录与同一主体 |
| `Characterization`、`TwoItems`、`Order` | 委托附加条件的独立性、二事项分类与重排定理 |
| `Oversight`、`Interpretations` | 广义安全、异议、裁断、解释敏感性及抹平默认强度的负对照 |
| `Audit`、`Cases` | 范围门、批量查询与 58 组测试 |
| `Counterchecks`、`FinalReview` | 审稿 C 的独立见证和补证 |
| `tests/theorems.tsv` | 每条命名定理的 Lean 行号、依赖、对应原文及解释级别 |
| `tests/cases.tsv`、`tests/mutations.tsv` | 实算案例及类型正确、语义改变的变异见证 |
| `docs/reviews/` | 三份盲审、三份代码复审、一份补充终审 |
| `docs/Decisions.md` | 修订处理、保留限制与不成立的外推 |
| `docs/Semantics.md` | 形式化假设、定理导读与边界 |

## 使用约定

1. 所有 L 数字均为原始 Markdown 物理行，不能直接套用网页阅读视图的行号。标签可同时关联数行，同一行可含多项判断。行号引用不表示已形式化整行。
2. `audit` 的入口区分面向一般用户开放的主线 Claude 模型、范围未知和范围外。输出是逐查询的局部规范依据。输入代表已经解释过的事实，布尔字段省略表示确实采用声明中的值，绝不代表未知。未知请用变量或枚举相容的事实补全。`[]` 只表示当前查询没有生成依据。批次不会自动合并各条消息的指代，同案关联见 `Link`。
3. 依赖检查覆盖主库中所有顶层 `theorem`（一行一个声明开头）。其中含辅助引理与测试，未计 `example`。不允许 `sorry`、项目公理或原生计算捷径。本版 138 条中 50 条无公理依赖、64 条仅 propext、2 条仅 Quot.sound、22 条两者均有。工程验证假设信任本地固定工具链、Python 与人工映射，不能把校验器自身当作独立验证英文含义的内核。
4. 若有意更改译表，先更新文档和对照样例，再运行 `python3 tools/freeze.py --write`、`python3 tools/verify.py --record` 并审查差异。写入模式也会刷新导读。通常验证不需要写入模式。输入英文及上游 Git 对象有独立固定值，改动不属于刷新派生文件。

## 上游凭据

GitHub API 在取回时将提交标为已验证。工具按 Git 的对象编码重算 commit、tree、四个随附 blob 的对象名，另以 SHA-256 固定 v2。只带 v1 的树条目，不带 v1 正文。未独立核验签名证书或 GitHub 密钥。若需外部核对，可以用以下命令与 `source/PIN.json` 比较。

```sh
git hash-object source/20261221-constitution.md
curl -fsSL https://raw.githubusercontent.com/anthropics/claude-constitution/6ac324c75ae4c1e52c222b0a4c7ad10a2269a6f6/20261221-constitution.md -o independent.md
cmp independent.md source/20261221-constitution.md
```
