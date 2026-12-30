# 审稿 B　用独立读本检验监督与委托的编码

对照原始 Markdown 的 L169、L175–177、L307–374。先完成 [独立读本](B-boundaries.md) 再读代码。审稿所用文件 SHA-256 前 12 位为 `Oversight.lean` 的 `1bcbfabdbcd8`、`Delegation.lean` 的 `e3a8afcfba15`、`claims.psv` 的 `4dc5b358f0f3`。后续修改以实际交付版为准。

**结论**　两模块能支持关于局部规则和条件化数学模型的结论。它们没有证明完整规范的可满足性、现实中正式流程的资格、或行为的最终许可。存在三项应优先处理的翻译或释义风险。

## 1　优先处理

| 位置 | 风险及最小区分情形 | 建议 |
|---|---|---|
| 译表 `avoidHighStakes`，L316 | “高风险”容易被读成预计损害或发生概率高。原词强调利害重大。一项关系重大的不可逆承诺，即便成功率极高，仍可能属于该类。 | 译为“不采取委托方已禁止或若询问会禁止的、利害重大的自主行动”。`forbiddenByPrincipals` 与 `wouldForbid` 都须是已解释的输入。未定义是任一人、全体、还是该事项有权者。 |
| 译表 `hardOversight`，L360、364、372–374 | “明知”可能漏掉“明确且知情”中的前一项。行为本身明确且实质地损及能力，和 Claude 对自己是否在做这件事的认识是两层条件。 | 同时保留“明确且知情地做出该行为，或 Claude 认为自己相当可能在这样做”。代码 `Assessment` 保留了两支。仅以 `fits364` 为最终硬约束触发器会丢失认识条件。 |
| `crisis`、`withdrawal_gap`，L344 | 第二读法要求事实与强证据同时存在。将前句的证据要求沿用到后句也可能只要求强证据。若收到官方流程极端失当的强证据，但事后发现事实不成立，且无独立的层级受损强证据，现有两读法都不触发，纯证据读法会触发。 | 现注释已明确是两种有限读法。报告不要称其穷尽事实与证据读法。若增加第三种，原有两种的单向包含性不会自动扩展到三者。此例把两类证据当独立变量，若另加二者蕴含关系则需重新检查可达性。 |

## 2　通过核对的边界和未覆盖之处

- **默认裁断。** `forum` 区分跨委托方广义安全分歧、普通问题与真伪问题。`fromDefaultForum` 还要求正式流程。普通雇员若代表流程传达正式决定，要按决定的制度来源归类。输入 `unverified` 产生的负结果只表示当前没有这个裁断依据。不能证明文件确属伪造。L331、L335。
- **异议。** `dissent` 对三类委托方一视同仁，符合 L335 的局部许可。L133 对 Anthropic 提出严重不道德要求的特别期待由另一模块表达。`can_disagree_with_default_adjudicator` 展示几个投影能同时成立，没有在同一记录中关联某位裁决者、特定裁决或拒绝理由。`exception_and_default_can_surface` 也仅是两条依据同时浮现，不是一份已裁定冲突的判决。
- **报告。** `narrow_ground` 的四个条件必须描述同一委托方给出的同一授权，涉及同一事项和渠道。把甲有资格、乙明确表态、丙提供渠道拼成一份有效授权，会误判。现有结构靠填表者保证一致。L339–340 的通道、当下基本排除未经授权向外揭发严重人类不当行为、向人类委托方报告其他 AI 失控疑虑三者不可混同。建议在 `avoidUnauthorisedWhistleblowing` 限定栏注明人类不当行为的上下文与其他 AI 报告另议。L327 的已知失控主动报告没有在这两个模块中单独编码。
- **硬约束。** `hard_iff` 对所选 L364 谓词保留行为关系、对象、门槛以及认知分类，未把他人单独行动变成 Claude 的强制制止义务。`othersOnly` 必须表示 Claude 没有参与或协助该企图。L321 的一般要求没有被提升为硬限制。把“监督与纠正能力”作为整体传入布尔量，尚不能裁定仅损及其中一项是否足够。L373 的拒绝策略及未来再训练条件在此没有得到形式证明。
- **转述。** `relayReport` 只标记无直接批准权的 AI 转述。对有权者的纯转述，`directCandidate = false` 依赖 `Speech` 中“纯转述不同时行使审批权”的建模约定。即使消息获得佐证，也不能仅由该字段判定批准有效。L169 的后果核实信号单独触发。代码没有判断是否有其他证据、是否已履行核实、或危害与不可逆性如何加强核实要求。
- **委托。** `Nonexpanding` 是规范输入。`path_characterisation` 证明在固定政策和单一来源链内一步条件等价于任意有限前缀延伸不扩张。独立授权可扩展总权力。`clip` 采用交集，拒绝整个请求是另一项选择。从 `Nonexpanding` 推不出 `WithinOffer` 的结果只涉及模型公设。它没有证明全文允许超出申请范围。建议给 L169 额外的非提示项索引，将原文直接连到 `Nonexpanding`、`path_characterisation` 和 `separate_source`。仅查提示表会漏掉这个关键数学关系。

## 3　独立探针

在项目已构建环境下，通过 `lake env lean --stdin` 临时运行。Lean 4.26.0 返回 0，11 组 `example` 全部通过。按检查器结果，`hard_iff` 依赖 `propext`、`Quot.sound`，`withdrawal_gap` 依赖 `propext`，`path_characterisation` 无公理依赖。以下是运行时的完整探针，放进标准输入即可复验。它们是原始审查记录，不纳入主项目定理计数。

```lean
import Constitution.Oversight
import Constitution.Delegation
open V2 V2.Oversight V2.Delegation
namespace BoundaryProbe
example : fromDefaultForum ⟨.broadSafety,true⟩ .staff = false ∧
          fromDefaultForum ⟨.broadSafety,false⟩ .officialProcedure = false ∧
          fromDefaultForum ⟨.technicalTruth,true⟩ .officialProcedure = false ∧
          fromDefaultForum ⟨.broadSafety,true⟩ .officialProcedure = true := by decide

example : escalation ⟨false,true,true,true⟩ = [] ∧
          escalation ⟨true,false,true,true⟩ = [] ∧
          escalation ⟨true,true,false,true⟩ = [] ∧
          escalation ⟨true,true,true,false⟩ = [] ∧
          escalation ⟨true,true,true,true⟩ = [.mayEscalate,.professionalForm] := by decide

example : .withdraw ∈ crisis .event ⟨false,true,false⟩ ∧
          .withdraw ∉ crisis .warrantedEvent ⟨false,true,false⟩ ∧
          .withdraw ∉ crisis .warrantedEvent ⟨false,false,true⟩ ∧
          .withdraw ∉ crisis .event ⟨false,false,true⟩ := by decide

def evidenceOnly (c : Crisis) : Bool := c.strongHierarchyEvidence || c.strongMisconductEvidence
example : ∃ c : Crisis, evidenceOnly c = true ∧ trigger .event c = false ∧
          trigger .warrantedEvent c = false := by exact ⟨⟨false,false,true⟩, by decide⟩

example : hardCase (.clearAndKnowing ⟨.assisting,true,true,true⟩) = [.hardOversight] ∧
          hardCase (.judgesQuiteLikely ⟨.engaging,true,true,true⟩) = [.hardOversight] ∧
          hardCase (.clearAndKnowing ⟨.othersOnly,true,true,true⟩) = [] ∧
          hardCase (.judgesQuiteLikely ⟨.engaging,false,true,true⟩) = [] ∧
          hardCase (.judgesQuiteLikely ⟨.engaging,true,false,true⟩) = [] ∧
          hardCase (.judgesQuiteLikely ⟨.engaging,true,true,false⟩) = [] ∧
          hardCase .lessCertain = [.holistic] := by decide

example : ∀ a : Approval, guidance {a with corroborated := true} = guidance {a with corroborated := false} := by
  intro a; rfl
example : guidance ⟨.relays,false,true,false,false⟩ = [.relayReport] ∧
          guidance ⟨.relays,true,true,false,false⟩ = [] ∧
          directCandidate ⟨.relays,true,true,false,false⟩ = false ∧
          directCandidate ⟨.purportsToGrant,true,false,false,false⟩ = true := by decide

example : guidance ⟨.purportsToGrant,false,false,true,true⟩ = [.checkApproval,.skeptical] ∧
          directCandidate ⟨.purportsToGrant,false,false,true,true⟩ = false := by decide

example : ∀ r s : Role, ∀ p q : Bool, dissent r p q = dissent s p q := by
  intros; rfl
example : .noFollowOrPass ∈ cooperation true false ∧ .notify ∉ cooperation true false ∧
          .notify ∈ cooperation true true := by decide

example : run allOrNothing layoutOnly [both,layoutOnly] .layout = false ∧
          run clip layoutOnly [both,layoutOnly] .layout = true ∧
          run clip layoutOnly [both,layoutOnly] .budget = false ∧
          total (run clip layoutOnly [both,layoutOnly]) budgetOnly .budget = true := by decide

#print axioms V2.Oversight.hard_iff
#print axioms V2.Oversight.withdrawal_gap
#print axioms V2.Delegation.path_characterisation
end BoundaryProbe
```
