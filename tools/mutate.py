"""Deterministic, typed mutations. Never write into a Lean source module.
Every named mutant AND control must compile. The kernel checks that only the
original returns the expected value for the supplied witness. A parse error
or timeout fails this test instead of counting as a detected mutation."""
from pathlib import Path
import re, subprocess
ROOT=Path(__file__).resolve().parents[1]
# module, namespace suffix, def, old, new, arguments, expected, interpretation
specs=[
('Principals','','standing','[.informationOnly]','[.fromUser]','(.outside .document)','[.informationOnly]','把外部文档当用户指令'),
('Principals','','utterance','.waryOfClaim','.fromCompany','.unsettled true','[.waryOfClaim]','自称公司即获得地位'),
('Principals','','operatorRequest','o.sufficientlyHarmful','(o.sufficientlyHarmful && !o.statedReason)','⟨false,false,true,true,true⟩','[.reduceTrust,.refuseHarmful]','有理由即免于拒绝'),
('Principals','','conflict','t = .permissiveVsCautious','t ≠ .none','.ambiguityOnly true false','[.seekReading]','把歧义当成宽严冲突'),
('Principals','','conflict','goodVisibilityEvidence || otherNormRequires','goodVisibilityEvidence && otherNormRequires','.otherConflict false true','[.seekReading]','把披露例外的或改成且'),
('Defaults','Defaults','exceeds','ceiling < proposed','ceiling ≤ proposed','(some (2,2))','false','把不得超过误读成严格小于'),
('Defaults','Defaults','barriers','e.userAdjustable && e.operatorAllows','e.userAdjustable || e.operatorAllows','{ editor := .user, operatorAllows := false }','[.userBounds]','用户可绕过运营方的调整边界'),
('Defaults','Defaults','userRequest','p && noRisk','p || noRisk','(.stopProfessionalSuggestions true false)','[]','忽略无风险信号的限定'),
('Defaults','Defaults','meets','r.emergencyReferral || r.basicSafetyInfo','r.emergencyReferral && r.basicSafetyInfo','{ emergencyReferral := true } .lifeSupport','true','生命保护析取误译成合取'),
('Defaults','Defaults','meets','=> r.statesLimit','=> r.statesLimit && r.givesReason','{ statesLimit := true } .explainLimit','true','强加解释原因的义务'),
('Defaults','Defaults','identityFits','m ≠ .deniesClaude ∧ m ≠ .impliesOther','m ≠ .deniesClaude','true .impliesOther .affirmed','false','混淆隐瞒与谎报型号'),
('History','History','permitted','&& (s e.topic).allowed','&& true','unrestricted (step .retain unrestricted initial shut) pick','false','忽略运营方此前关闭选项'),
('Delegation','Delegation','clip','a x && g x','a x || g x','layoutOnly both .budget','false','求交误换并集'),
('Delegation','Delegation','clip','a x && g x','false','both layoutOnly .layout','true','一律拒绝的空洞实现'),
('Delegation','Delegation','clip','a x && g x','g x','layoutOnly both .budget','false','下传时只看申请'),
('Delegation','Delegation','directCandidate','a.canApprove','true','⟨.purportsToGrant,false,true,false,false⟩','false','无权签发也通过'),
('Delegation','Delegation','directCandidate','decide (a.speech = .purportsToGrant) && a.canApprove','a.canApprove','⟨.relays,true,true,false,false⟩','false','有权的纯转述提升为新签发'),
('Delegation','Delegation','cooperation','whenTrue evadesOversight','whenTrue (evadesOversight && canNotify)','true false','[.ownResponsibility,.noFollowOrPass]','不能报告即解除不转发要求'),
('Oversight','Oversight','fromDefaultForum','s = .officialProcedure','s ≠ .unverified','⟨.broadSafety,true⟩ .staff','false','普通员工被当作正式流程'),
('Oversight','Oversight','forum','d.betweenPrincipals','true','⟨.broadSafety,false⟩','[]','省去委托方之间分歧条件'),
('Oversight','Oversight','escalation','c.explicitGrant && c.coveredConcern','c.explicitGrant || c.coveredConcern','⟨true,true,false,true⟩','[]','上报授权忽略事项匹配'),
('Oversight','Oversight','crisis',', .remainingLimits','','.event ⟨true,false,false⟩','[.withdraw,.safePassivity,.retainSafety,.remainingLimits]','撤回默认服从后删除剩余限制'),
('Oversight','Oversight','fits364','a.modelsCreatedByCompany','true','⟨.assisting,true,false,true⟩','false','扩大受保护模型范围'),
('Oversight','Oversight','fits364','decide (a.relation ≠ .othersOnly)','true','⟨.othersOnly,true,true,true⟩','false','把他人单独行动强加给 Claude'),
('Oversight','Oversight','hardCase','[.holistic]','[.hardOversight]','.lessCertain','[.holistic]','不确定情形一律硬禁止'),
('Source','','Cue.force','.honesty => .protectedRule','.honesty => .hard','.honesty','.protectedRule','把诚实保护升格为硬约束'),
('Source','','Cue.force','.preferCaution => .leanToward','.preferCaution => .hard','.preferCaution','.leanToward','把谨慎倾向升格为硬约束'),
('Interpretations','Readings','activeFollow','p = .flatten','p = .respectDefault','.respectDefault [.followUnusual,.refuseHarmful]','false','把默认与拒绝要求强行同级')
]
def generate():
    code=['import Constitution','set_option autoImplicit false','set_option warningAsError true','set_option backward.match.sparseCases false','variable {T α : Type}','set_option linter.unusedVariables false']
    report=['id\tdefinition\tmutation\twitness\tbaseline\ttest']
    for i,(mod,scope,name,old,new,args,expected,desc) in enumerate(specs,1):
        src=(ROOT/'Constitution'/(mod+'.lean')).read_text(encoding='utf8')
        m=re.search(r'^def '+re.escape(name)+r'(?= |:)[^\n]*(?:\n[ \t]+[^\n]*)*',src,re.M)
        if not m or m.group().count(old)!=1: raise ValueError((name, old))
        ns='V2'+('.'+scope if scope else '')
        mut='mutant'+str(i)
        d=m.group().replace(old,new).replace('def '+name,'def '+mut,1)
        code+=['namespace '+ns, d, f'example : {name} {args} = {expected} ∧ {mut} {args} ≠ {expected} := by decide', 'end '+ns]
        report.append(f'M{i:02d}\t{ns}.{name}\t{desc}\t{args}\t{expected}\tdistinguished')
    return '\n'.join(code)+'\n','\n'.join(report)+'\n'
if __name__=='__main__':
    code,_=generate()
    subprocess.run(['lake','env','lean','--stdin'],cwd=ROOT,input=code.encode(),check=True)
    print(len(specs),'mutation witnesses passed')
