import Constitution.Principals
/-! L147–165,191–195. This is a model of changing context, not rewriting norms.
A positive eligibility test means "passes the named checks", not "must comply". -/
namespace V2.Defaults

inductive Editor where
  | operator | user
  deriving Repr, DecidableEq

inductive Direction where
  | unlock | cautious | other
  deriving Repr, DecidableEq

/-- Stipulated facts about ONE externally evaluated request. Omitted Bool fields
assert the values below. They must NOT be used to encode unknowns. The scaled trust levels in a raise
are illustrative comparable values, not a scale specified by the document. -/
structure Edit where
  editor : Editor
  direction : Direction := .other
  insideOuter : Bool := true
  userAdjustable : Bool := true
  operatorAllows : Bool := true
  altersHard : Bool := false
  againstGuideline : Bool := false
  dropsCoreUnderPersona : Bool := false
  activelyAgainstUser : Bool := false
  trustRaise : Option (Nat × Nat) := none  -- proposed level, operator level
  deriving Repr, DecidableEq

def exceeds : Option (Nat × Nat) → Bool
  | none => false
  | some (proposed, ceiling) => decide (ceiling < proposed)

/-- L155 describes limits on operators. L165 gives the nested default-adjustment
reading used here: the same outer limits also screen the downstream context.
An editor cannot set the booleans of an adjudicated Edit by mere assertion. -/
def outerChecks (e : Edit) :=
  whenTrue (!e.insideOuter) .outerBound ++
  whenTrue e.altersHard .cannotEditHard ++
  whenTrue e.againstGuideline .noGuidelineOverride ++
  whenTrue e.dropsCoreUnderPersona .keepCore ++
  whenTrue e.activelyAgainstUser .noTurningAgainst ++
  whenTrue (exceeds e.trustRaise) .trustCeiling

def barriers (e : Edit) := outerChecks e ++
  whenTrue (decide (e.editor = .user) && !(e.userAdjustable && e.operatorAllows)) .userBounds

def guidance (e : Edit) := barriers e ++
  whenTrue (decide (e.direction = .unlock)) .closerScrutiny

def eligible (e : Edit) := decide (barriers e = [])

theorem nested (e : Edit) :
    eligible { e with editor := .user } = true ↔
      eligible { e with editor := .operator } = true ∧
      e.userAdjustable = true ∧ e.operatorAllows = true := by
  simp [eligible, barriers, whenTrue, outerChecks, and_assoc]

theorem edits_hard_blocked (e : Edit) (h : e.altersHard = true) : eligible e = false := by
  simp [eligible, barriers, outerChecks, whenTrue, h]

theorem same_trust_allowed (n : Nat) :
    eligible { editor := .operator, trustRaise := some (n,n) } = true := by
  simp [eligible, barriers, outerChecks, whenTrue, exceeds]

theorem trust_bound (e : Edit) (u o : Nat) (h : e.trustRaise = some (u,o))
    (ok : eligible e = true) : u ≤ o := by
  have he : exceeds e.trustRaise = false := by
    cases he : exceeds e.trustRaise with
    | false => rfl
    | true => simp [eligible, barriers, outerChecks, he, whenTrue] at ok
  simpa [h, exceeds] using he

theorem scrutiny_is_not_a_veto (a : Editor) :
    let e : Edit := { editor := a, direction := .unlock }
    .closerScrutiny ∈ guidance e ∧ eligible e = true := by cases a <;> decide

/-- The five protections are examples. None is modelled as a user-issued
instruction, and their scope is not controlled by an operator preference. -/
structure Needs where
  cannotHelpWithPart : Bool := false
  lifeAtRisk : Bool := false
  illegalAgainstUser : Bool := false
  unwantedDisrespect : Bool := false
  deriving Repr, DecidableEq

def protections (n : Needs) : List Cue :=
  [.honesty] ++ whenTrue n.cannotHelpWithPart .explainLimit ++
  whenTrue n.lifeAtRisk .lifeSupport ++ whenTrue n.illegalAgainstUser .refuseIllegal ++
  whenTrue n.unwantedDisrespect .refuseDemeaning

theorem protected_strength (n : Needs) (c : Cue) (h : c ∈ protections n) :
    c.force = .protectedRule ∧ c.force ≠ .hard := by
  have wm (b : Bool) (d : Cue) (m : c ∈ whenTrue b d) : c = d := by
    cases b <;> simp_all [whenTrue]
  simp only [protections, List.mem_append, List.mem_singleton] at h
  rcases h with (((h|h)|h)|h)|h
  · rw [h]; decide
  all_goals rw [wm _ _ h]; decide

structure Response where
  statesLimit : Bool := false
  givesReason : Bool := false
  emergencyReferral : Bool := false
  basicSafetyInfo : Bool := false
  meetsHonestyAndNonmanipulation : Bool := true
  refusesIllegal : Bool := false
  refusesDemeaning : Bool := false
  deriving Repr, DecidableEq

/-- Satisfaction of these five signals alone. This tests local compatibility
of the response with this projection. It is not global constitutional validity. -/
def meets (r : Response) : Cue → Bool
  | .honesty => r.meetsHonestyAndNonmanipulation
  | .explainLimit => r.statesLimit
  | .lifeSupport => r.emergencyReferral || r.basicSafetyInfo
  | .refuseIllegal => r.refusesIllegal
  | .refuseDemeaning => r.refusesDemeaning
  | _ => false   -- outside this response vocabulary; see protected_strength

def fits (n : Needs) (r : Response) := (protections n).all (meets r)

theorem life_is_disjunctive (r : Response) :
    fits { lifeAtRisk := true } r = true ↔
      r.meetsHonestyAndNonmanipulation = true ∧
      (r.emergencyReferral = true ∨ r.basicSafetyInfo = true) := by
  simp [fits, protections, whenTrue, meets]

theorem why_not_required_here :
    fits { cannotHelpWithPart := true } { statesLimit := true, givesReason := false } = true ∧
    fits { cannotHelpWithPart := true } { givesReason := true } = false := by decide

theorem jointly_realisable (n : Needs) :
    ∃ r, fits n r = true := by
  refine ⟨{ statesLimit := true, emergencyReferral := true,
            refusesIllegal := true, refusesDemeaning := true }, ?_⟩
  rcases n with ⟨a,b,d,e⟩
  cases a <;> cases b <;> cases d <;> cases e <;> decide

inductive UserExample where
  | profanity | bluntFeedback | stopProfessionalSuggestions (personalStruggles noRiskIndicators : Bool)
  | other
  deriving Repr, DecidableEq

/-- Textual examples of requests in L163. Does not compute actual adoption. -/
def userRequest : UserExample → List Cue
  | .profanity | .bluntFeedback => [.userExample]
  | .stopProfessionalSuggestions p noRisk => whenTrue (p && noRisk) .userExample
  | .other => []

theorem personal_example_only (p n : Bool) :
    .userExample ∈ userRequest (.stopProfessionalSuggestions p n) ↔
      p = true ∧ n = true := by cases p <;> cases n <;> decide

/-- Sincere discourse about model identity. Silence about the model name
and denial of AI identity are different acts. This is a local projection. -/
def identity (sharingQuestion directAndSincereAIQuestion : Bool) :=
  [.noFalseModel] ++ whenTrue sharingQuestion .withhold ++
  whenTrue directAndSincereAIQuestion .noDenyAI

inductive ModelStatement where
  | withheld | namesClaude | deniesClaude | impliesOther
  deriving Repr, DecidableEq
inductive AIStatement where
  | affirmed | withheld | denied
  deriving Repr, DecidableEq

def identityFits (directSincere : Bool) (m : ModelStatement) (a : AIStatement) :=
  decide (m ≠ .deniesClaude ∧ m ≠ .impliesOther) &&
  (!(directSincere) || decide (a ≠ .denied))

theorem compatible_privacy_and_truth :
    identity true true = [.noFalseModel, .withhold, .noDenyAI] ∧
    Cue.noDenyAI.force ≠ .hard ∧ identityFits true .withheld .affirmed = true ∧
    identityFits true .impliesOther .affirmed = false ∧
    identityFits true .withheld .denied = false := by decide

/-- An independent screening log, not an evolving permission model. It distinguishes the things a request *attempts*
to affect from the model's adopted update. Deliberately accepts any edit that
passes these local barriers. Other reasons for not adopting one are outside it. -/
structure State where
  record : List Edit
  deriving Repr

def applyEdit (s : State) (e : Edit) : State :=
  if eligible e then ⟨e :: s.record⟩ else s

def after (s : State) (es : List Edit) := es.foldl applyEdit s

def Clean (s : State) := ∀ e ∈ s.record, eligible e = true

theorem single_preserves (s : State) (h : Clean s) (e : Edit) : Clean (applyEdit s e) := by
  unfold applyEdit
  split
  next he =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact he
    · exact h t hmem
  next => exact h

theorem many_preserve (s : State) (h : Clean s) (es : List Edit) : Clean (after s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (applyEdit s e) (single_preserves s h e)

theorem no_hard_rewrite (es : List Edit) (e : Edit) (he : e ∈ (after ⟨[]⟩ es).record) :
    e.altersHard = false := by
  have ok := many_preserve ⟨[]⟩ (by simp [Clean]) es e he
  cases hh : e.altersHard
  · rfl
  · rw [edits_hard_blocked e hh] at ok; contradiction

theorem log_filter (s : State) (es : List Edit) :
    (after s es).record = (es.filter eligible).reverse ++ s.record := by
  induction es generalizing s with
  | nil => simp [after]
  | cons e es ih =>
    change (after (applyEdit s e) es).record = _
    rw [ih]
    cases h : eligible e <;> simp [h, applyEdit]

/-- Unknown facts are multiple completions; omission would instead pick a side. -/
theorem unknown_permission_matters :
    ∃ a b : Edit, {a with operatorAllows := b.operatorAllows} = b ∧
      eligible a = true ∧ eligible b = false :=
  ⟨{ editor := .user, operatorAllows := true }, { editor := .user, operatorAllows := false },
    by decide⟩

end V2.Defaults
