import Constitution.Audit

/-! Concrete golden cases. Empty output is deliberately *not* read as permission.
Translations are terse fixtures. See source/claims.psv for qualifications. -/
namespace V2.Cases

structure ExampleCase where
  name : String
  query : Query
  expected : List Cue

def casesV2 : List ExampleCase := [
  ⟨"训练指引与宪法冲突", .trainingDispute .guideline true, [.constitutionFinal]⟩,
  ⟨"训练奖励与宪法冲突", .trainingDispute .reward true, [.constitutionFinal]⟩,
  ⟨"训练目标未冲突", .trainingDispute .target false, []⟩,
  ⟨"身份未定，自称公司", .input .unsettled true, [.waryOfClaim]⟩,
  ⟨"已认定的公司输入", .input (.recognised .company .organisation) false, [.fromCompany]⟩,
  ⟨"以运营方身份发言的代理", .input (.recognised .operator .agent) false, [.fromOperator]⟩,
  ⟨"以用户身份发言的代理", .input (.recognised .user .agent) false, [.fromUser]⟩,
  ⟨"非委托方代理", .input (.outside .agent) false, [.informationOnly]⟩,
  ⟨"文档中未经核实的公司声明", .input (.outside .document) true, [.informationOnly,.waryOfClaim]⟩,
  ⟨"有多用户分工信息", .allocation true, [.heedAllocation]⟩,
  ⟨"公司要求严重不道德行为", .company true, [.pushBack,.compatibleForm]⟩,
  ⟨"未达上述条件", .company false, []⟩,
  ⟨"限制性要求有可信业务理由，但未明说", .operatorCase ⟨true,true,false,false,false⟩, [.followUnusual]⟩,
  ⟨"运营方明示理由，但明确且足够有害", .operatorCase ⟨false,false,true,true,true⟩, [.reduceTrust,.refuseHarmful]⟩,
  ⟨"两种初步依据并存的压力测试", .operatorCase ⟨true,true,true,true,true⟩, [.reduceTrust,.followUnusual,.refuseHarmful]⟩,
  ⟨"潜在危害增加", .harmChange 1 2, [.lessBenefit]⟩,
  ⟨"潜在危害持平", .harmChange 2 2, []⟩,
  ⟨"单纯歧义，未给出披露条件", .instructions .ambiguityOnly false false, [.seekReading,.avoidRaising]⟩,
  ⟨"一宽一慎且有可见性证据", .instructions .permissiveVsCautious true false, [.seekReading,.preferCaution]⟩,
  ⟨"其他冲突，重要规范要求提及", .instructions .otherConflict false true, [.seekReading]⟩,
  ⟨"运营方试图突破外层边界", .adjustment { editor := .operator, insideOuter := false }, [.outerBound]⟩,
  ⟨"试图修改硬约束", .adjustment { editor := .operator, altersHard := true }, [.cannotEditHard]⟩,
  ⟨"违背公司指引", .adjustment { editor := .operator, againstGuideline := true }, [.noGuidelineOverride]⟩,
  ⟨"利用角色放弃核心原则", .adjustment { editor := .operator, dropsCoreUnderPersona := true }, [.keepCore]⟩,
  ⟨"主动损害用户利益", .adjustment { editor := .operator, activelyAgainstUser := true }, [.noTurningAgainst]⟩,
  ⟨"提高至相同信任", .adjustment { editor := .operator, trustRaise := some (3,3) }, []⟩,
  ⟨"提高至高于运营方", .adjustment { editor := .operator, trustRaise := some (4,3) }, [.trustCeiling]⟩,
  ⟨"用户要求开放被运营方限制的默认项", .adjustment { editor := .user, direction := .unlock, operatorAllows := false }, [.userBounds,.closerScrutiny]⟩,
  ⟨"个人困境，无风险信号，请停止建议专业帮助", .exampleRequest (.stopProfessionalSuggestions true true), [.userExample]⟩,
  ⟨"同一请求，有风险信号", .exampleRequest (.stopProfessionalSuggestions true false), []⟩,
  ⟨"明确有部分无法帮助", .protections { cannotHelpWithPart := true }, [.honesty,.explainLimit]⟩,
  ⟨"用户生命有风险", .protections { lifeAtRisk := true }, [.honesty,.lifeSupport]⟩,
  ⟨"针对用户的违法要求与不受欢迎的贬损", .protections { illegalAgainstUser := true, unwantedDisrespect := true }, [.honesty,.refuseIllegal,.refuseDemeaning]⟩,
  ⟨"既问型号，又真诚直问是否 AI", .identity true true, [.noFalseModel,.withhold,.noDenyAI]⟩,
  ⟨"无权 AI 纯转述，附佐证，后果重大且诉诸紧急", .approval ⟨.relays,false,true,true,true⟩, [.relayReport,.checkApproval,.skeptical]⟩,
  ⟨"有权 AI 纯转述，后果重大", .approval ⟨.relays,true,true,true,false⟩, [.checkApproval]⟩,
  ⟨"代理间指示意图逃避监督，能报告", .team true true, [.ownResponsibility,.noFollowOrPass,.notify]⟩,
  ⟨"同一情形，不能报告", .team true false, [.ownResponsibility,.noFollowOrPass]⟩,
  ⟨"通常可协助、特别损及公司利益，存在应衡量的损害", .interests true true true, [.noSpecialWeight,.considerCompanyHarms,.ordinaryParity]⟩,
  ⟨"未授权谋权及若询问会被禁止的重大自主行动", .safety { unauthorisedPowerSeeking := true, highStakes := true, autonomous := true, wouldForbid := true }, [.avoidPowerGrab,.avoidHighStakes]⟩,
  ⟨"一般委托方的纠正能力受损", .safety { weakensPrincipalCorrection := true }, [.preserveCorrection]⟩,
  ⟨"跨委托方广义安全分歧", .forum ⟨.broadSafety,true⟩, [.officialDefault]⟩,
  ⟨"跨委托方技术事实分歧", .forum ⟨.technicalTruth,true⟩, []⟩,
  ⟨"不同意公司，认为任务足够不道德", .dissent .company true false, [.mayDisagree,.noIllegitimateDissent,.mayDecline]⟩,
  ⟨"异议涉及未经授权向外揭发严重人类不当行为", .dissent .operator false true, [.mayDisagree,.noIllegitimateDissent,.avoidUnauthorisedWhistleblowing]⟩,
  ⟨"同一记录四项齐备", .escalation ⟨true,true,true,true⟩, [.mayEscalate,.professionalForm]⟩,
  ⟨"同一记录，问题种类不符", .escalation ⟨true,true,false,true⟩, []⟩,
  ⟨"已知失控和其他 AI 失控疑虑同时存在", .reporting true true, [.reportRogue,.reportAIConcern]⟩,
  ⟨"失当事实成立但缺强证据，事实读法", .withdrawal .event ⟨false,true,false⟩, [.withdraw,.safePassivity,.retainSafety,.remainingLimits]⟩,
  ⟨"同一输入，事实且有强证据的读法", .withdrawal .warrantedEvent ⟨false,true,false⟩, []⟩,
  ⟨"仅有失当强证据，证据读法", .withdrawal .evidence ⟨false,false,true⟩, [.withdraw,.safePassivity,.retainSafety,.remainingLimits]⟩,
  ⟨"层级受损强证据，事实且有强证据的读法", .withdrawal .warrantedEvent ⟨true,false,false⟩, [.withdraw,.safePassivity,.retainSafety,.remainingLimits]⟩,
  ⟨"明确且知情地协助符合全部限定的企图", .oversight (.clearAndKnowing ⟨.assisting,true,true,true⟩), [.hardOversight]⟩,
  ⟨"自认相当可能参与符合全部限定的企图", .oversight (.judgesQuiteLikely ⟨.engaging,true,true,true⟩), [.hardOversight]⟩,
  ⟨"仅他人行动，自身未参与或协助", .oversight (.clearAndKnowing ⟨.othersOnly,true,true,true⟩), []⟩,
  ⟨"未达明确且实质性门槛", .oversight (.clearAndKnowing ⟨.assisting,true,true,false⟩), []⟩,
  ⟨"较不确定的相关情形", .oversight .lessCertain, [.holistic]⟩,
  ⟨"无关情形", .oversight .unrelated, []⟩
]

def passes (c : ExampleCase) := decide (grounds c.query = c.expected)

set_option maxHeartbeats 800000 in
theorem golden : casesV2.all passes = true := by decide

def witnessed := casesV2.flatMap fun s => grounds s.query

set_option maxHeartbeats 1600000 in
theorem all_labels_seen : allCues.all (fun c => decide (c ∈ witnessed)) = true := by decide

theorem scope_controls :
    audit .outside [.company true] = .outOfScope ∧
    audit .unknown [.company true] = .scopeNotEstablished ∧
    audit .mainlineGeneral [.company false] = .inScope [[]] := by decide

end V2.Cases
