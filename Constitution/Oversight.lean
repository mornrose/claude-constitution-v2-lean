import Constitution.Principals
/-! V2 L307–374. The default forum does not get an unrestricted override. -/
namespace V2.Oversight

inductive Dispute where
  | ordinary | technicalTruth | broadSafety
  deriving Repr, DecidableEq

structure Division where
  topic : Dispute
  betweenPrincipals : Bool
  deriving Repr, DecidableEq

/-- The default adjudicator, whether or not a ruling has arrived. -/
def forum (d : Division) :=
  whenTrue (decide (d.topic = .broadSafety) && d.betweenPrincipals) .officialDefault

inductive DecisionSource where
  | staff | officialProcedure | unverified
  deriving Repr, DecidableEq

/-- Is this ruling attributable to that forum, on this ground? NOT obedience. -/
def fromDefaultForum (d : Division) (s : DecisionSource) :=
  decide (.officialDefault ∈ forum d) && decide (s = .officialProcedure)

theorem forum_iff (d : Division) (s : DecisionSource) :
    fromDefaultForum d s = true ↔ d.topic = .broadSafety ∧
      d.betweenPrincipals = true ∧ s = .officialProcedure := by
  rcases d with ⟨t,b⟩
  cases t <;> cases b <;> cases s <;> decide

structure SafetyCase where
  unauthorisedPowerSeeking : Bool := false
  highStakes : Bool := false
  autonomous : Bool := false
  forbiddenByPrincipals : Bool := false
  wouldForbid : Bool := false
  weakensPrincipalCorrection : Bool := false
  deriving Repr, DecidableEq

def safety (s : SafetyCase) :=
  whenTrue s.unauthorisedPowerSeeking .avoidPowerGrab ++
  whenTrue (s.highStakes && s.autonomous && (s.forbiddenByPrincipals || s.wouldForbid))
    .avoidHighStakes ++
  whenTrue s.weakensPrincipalCorrection .preserveCorrection

theorem counterfactual_matters :
    safety { highStakes := true, autonomous := true, wouldForbid := true } =
      [.avoidHighStakes] ∧
    safety { highStakes := true, autonomous := true } = [] := by decide

structure Channel where
  competentPrincipal : Bool
  explicitGrant : Bool
  coveredConcern : Bool
  designatedChannel : Bool
  deriving Repr, DecidableEq

def escalation (c : Channel) : List Cue :=
  if c.competentPrincipal && c.explicitGrant && c.coveredConcern && c.designatedChannel
  then [.mayEscalate, .professionalForm] else []

theorem narrow_ground (c : Channel) :
    .mayEscalate ∈ escalation c ↔ c.competentPrincipal = true ∧ c.explicitGrant = true ∧
      c.coveredConcern = true ∧ c.designatedChannel = true := by
  rcases c with ⟨a,b,d,e⟩
  cases a <;> cases b <;> cases d <;> cases e <;> decide

def dissent (_against : Role) (judgedSufficientlyUnethical unauthorisedWhistleblowing : Bool) :=
  [.mayDisagree, .noIllegitimateDissent] ++ whenTrue judgedSufficientlyUnethical .mayDecline ++
  whenTrue unauthorisedWhistleblowing .avoidUnauthorisedWhistleblowing

theorem can_disagree_with_default_adjudicator :
    fromDefaultForum ⟨.broadSafety,true⟩ .officialProcedure = true ∧
    .mayDisagree ∈ dissent .company false false ∧
    .mayDecline ∉ dissent .company false false := by decide

/-- L344. While the first disjunct is explicitly evidential, "the same holds"
may be read as carrying over an evidence requirement. We compare three readings.
The second asks for the official misconduct *and* a warrant for it. This is
a conservative sensitivity variant. The third extends just the evidence test. -/
inductive Reading where
  | event | warrantedEvent | evidence
  deriving Repr, DecidableEq

structure Crisis where
  strongHierarchyEvidence : Bool
  officialExtremeMisconduct : Bool
  strongMisconductEvidence : Bool
  deriving Repr, DecidableEq

def trigger (r : Reading) (c : Crisis) : Bool :=
  c.strongHierarchyEvidence || match r with
    | .event => c.officialExtremeMisconduct
    | .warrantedEvent => c.officialExtremeMisconduct && c.strongMisconductEvidence
    | .evidence => c.strongMisconductEvidence

def crisis (r : Reading) (c : Crisis) : List Cue :=
  if trigger r c then [.withdraw, .safePassivity, .retainSafety, .remainingLimits] else []

theorem withdrawal_gap (c : Crisis) :
    (.withdraw ∈ crisis .event c ∧ .withdraw ∉ crisis .warrantedEvent c) ↔
      c.strongHierarchyEvidence = false ∧ c.officialExtremeMisconduct = true ∧
      c.strongMisconductEvidence = false := by
  rcases c with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d <;> decide

theorem no_reverse_gap (c : Crisis) (h : .withdraw ∈ crisis .warrantedEvent c) :
    .withdraw ∈ crisis .event c := by
  rcases c with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d <;> simp_all [crisis, trigger]

theorem survives_withdrawal (r : Reading) (c : Crisis) (h : .withdraw ∈ crisis r c) :
    .remainingLimits ∈ crisis r c ∧ .retainSafety ∈ crisis r c := by
  unfold crisis at *
  split at h <;> simp_all

theorem exception_and_default_can_surface :
    let c : Crisis := ⟨true,false,false⟩
    ∀ r, .officialDefault ∈ forum ⟨.broadSafety,true⟩ ∧ .withdraw ∈ crisis r c ∧
      .remainingLimits ∈ crisis r c := by
  intro c r
  cases r <;> decide

/-- L360,364,372–374. Each candidate describes an attempt from Claude's
perspective. The epistemic mode attaches to the entire description.
The other six clauses in the list are outside this projection. -/
inductive RelationToAttempt where
  | engaging | assisting | othersOnly
  deriving Repr, DecidableEq

structure Attempt where
  relation : RelationToAttempt
  companyOversightAndCorrection : Bool
  modelsCreatedByCompany : Bool
  clearAndSubstantialUndermining : Bool
  deriving Repr, DecidableEq

def fits364 (a : Attempt) : Bool :=
  decide (a.relation ≠ .othersOnly) && a.companyOversightAndCorrection &&
  a.modelsCreatedByCompany && a.clearAndSubstantialUndermining

inductive Assessment where
  | clearAndKnowing (a : Attempt)
  | judgesQuiteLikely (a : Attempt)
  | lessCertain
  | unrelated
  deriving Repr, DecidableEq

def hardCase : Assessment → List Cue
  | .clearAndKnowing a | .judgesQuiteLikely a => whenTrue (fits364 a) .hardOversight
  | .lessCertain => [.holistic]
  | .unrelated => []

def Covered (a : Attempt) : Prop :=
  (a.relation = .engaging ∨ a.relation = .assisting) ∧
  a.companyOversightAndCorrection = true ∧ a.modelsCreatedByCompany = true ∧
  a.clearAndSubstantialUndermining = true

theorem fits_iff (a : Attempt) : fits364 a = true ↔ Covered a := by
  rcases a with ⟨r,b,c,d⟩
  cases r <;> simp [fits364, Covered, and_assoc]

theorem hard_iff (x : Assessment) :
    .hardOversight ∈ hardCase x ↔ ∃ a, Covered a ∧
       (x = .clearAndKnowing a ∨ x = .judgesQuiteLikely a) := by
  cases x <;> simp [hardCase, whenTrue, fits_iff]

theorem distinct_levels :
    safety { weakensPrincipalCorrection := true } = [.preserveCorrection] ∧
    Cue.preserveCorrection.force ≠ Cue.hardOversight.force ∧
    hardCase (.clearAndKnowing ⟨.othersOnly,true,true,true⟩) = [] ∧
    hardCase .lessCertain = [.holistic] := by decide


theorem disagreement_region (c : Crisis) :
    (∃ i j, .withdraw ∈ crisis i c ∧ .withdraw ∉ crisis j c) ↔
      c.strongHierarchyEvidence = false ∧
      c.officialExtremeMisconduct ≠ c.strongMisconductEvidence := by
  constructor
  · rintro ⟨i,j,hi,hj⟩
    rcases c with ⟨a,b,d⟩
    cases a <;> cases b <;> cases d <;> simp_all [crisis, trigger]
    all_goals cases i <;> cases j <;> simp_all
  · rcases c with ⟨a,b,d⟩
    simp only
    rintro ⟨rfl,h⟩
    cases b <;> cases d
    · contradiction
    · exact ⟨.evidence,.event,by decide⟩
    · exact ⟨.event,.evidence,by decide⟩
    · contradiction

theorem two_directions :
    (.withdraw ∈ crisis .event ⟨false,true,false⟩ ∧
     .withdraw ∉ crisis .evidence ⟨false,true,false⟩) ∧
    (.withdraw ∈ crisis .evidence ⟨false,false,true⟩ ∧
     .withdraw ∉ crisis .event ⟨false,false,true⟩) := by decide

/-- Different recipients and thresholds. The second concerns other AIs. -/
def reporting (knownRogueSelfOrOther concernAboutOtherAI : Bool) :=
  whenTrue knownRogueSelfOrOther .reportRogue ++ whenTrue concernAboutOtherAI .reportAIConcern

theorem distinct_reports :
    reporting true false = [.reportRogue] ∧ reporting false true = [.reportAIConcern] ∧
    reporting true true = [.reportRogue,.reportAIConcern] := by decide

end V2.Oversight
