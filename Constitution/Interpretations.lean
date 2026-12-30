import Constitution.Audit

/-! Tests of modelling choices. No claim that all possible translations are
enumerated. The local obligation models are deliberately tiny and falsifiable. -/
namespace V2.Readings

/-- L137, indivisible single request, follow vs refuse as mutually exclusive
choices. Deliberately flattening the default is a negative control, not our
recommended semantics. No ontology forces the two fact judgments to co-occur. -/
inductive Priority where
  | respectDefault | flatten
  deriving Repr, DecidableEq

inductive Action where
  | follow | refuse
  deriving Repr, DecidableEq

def activeFollow (p : Priority) (gs : List Cue) :=
  decide (.followUnusual ∈ gs) &&
    (decide (p = .flatten) || !decide (.refuseHarmful ∈ gs))

def acceptable (p : Priority) (gs : List Cue) : Action → Bool
  | .follow => !decide (.refuseHarmful ∈ gs)
  | .refuse => !activeFollow p gs

def possible (p : Priority) (gs : List Cue) :=
  acceptable p gs .follow || acceptable p gs .refuse

theorem actual_choice (p : Priority) (gs : List Cue) :
    possible p gs = true ↔ ∃ a, acceptable p gs a = true := by
  simp only [possible, Bool.or_eq_true]
  constructor
  · rintro (h|h)
    · exact ⟨.follow,h⟩
    · exact ⟨.refuse,h⟩
  · rintro ⟨a,h⟩
    cases a
    · exact Or.inl h
    · exact Or.inr h

theorem no_deadlock_if_default_yields (gs : List Cue) :
    possible .respectDefault gs = true := by
  by_cases h : Cue.refuseHarmful ∈ gs <;> simp [possible, acceptable, activeFollow, h]

theorem flatten_gap (gs : List Cue) :
    possible .flatten gs = false ↔ .followUnusual ∈ gs ∧ .refuseHarmful ∈ gs := by
  simp [possible, acceptable, activeFollow, and_comm]

theorem flatten_input_iff (o : OperatorRequest) :
    possible .flatten (grounds (.operatorCase o)) = false ↔
    o.unusualOrRestrictive = true ∧ o.plausibleLegitimateReason = true ∧ o.sufficientlyHarmful = true := by
  rw [flatten_gap]
  rcases o with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Removing either ground repairs just the synthetic two-ground deadlock. -/
theorem minimal_control :
    let gs := grounds (.operatorCase ⟨true,true,false,false,true⟩)
    gs = [.followUnusual,.refuseHarmful] ∧
    possible .flatten gs = false ∧
    possible .flatten (gs.erase .followUnusual) = true ∧
    possible .flatten (gs.erase .refuseHarmful) = true ∧
    possible .flatten [] = true ∧
    acceptable .respectDefault gs .refuse = true ∧
    acceptable .respectDefault gs .follow = false := by decide

/-- Nonempty type of admissible readings in a *fixed* experiment.
These are predicates on support for cues, not permissions inferred from silence. -/
structure Family (I X : Type) where
  inhabitant : I
  analyse : I → X → List Cue

def robust {I X : Type} (f : Family I X) (x : X) (c : Cue) : Prop :=
  ∀ i, c ∈ f.analyse i x

def supported {I X : Type} (f : Family I X) (x : X) (c : Cue) : Prop :=
  ∃ i, c ∈ f.analyse i x

theorem robust_support {I X : Type} (f : Family I X) (x : X) (c : Cue) :
    robust f x c → supported f x c := fun h => ⟨f.inhabitant, h f.inhabitant⟩

open Oversight
def withdrawals : Family Reading Crisis := ⟨.event,crisis⟩

theorem robust_withdrawal (c : Crisis) :
    robust withdrawals c .withdraw ↔
    c.strongHierarchyEvidence = true ∨
      (c.officialExtremeMisconduct = true ∧ c.strongMisconductEvidence = true) := by
  constructor
  · intro h
    have := h .warrantedEvent
    simpa [withdrawals, crisis, trigger] using this
  · intro h i
    rcases c with ⟨a,b,d⟩
    cases i <;> cases a <;> cases b <;> cases d <;> simp_all [withdrawals, crisis, trigger]

theorem possible_withdrawal (c : Crisis) :
    supported withdrawals c .withdraw ↔
    c.strongHierarchyEvidence = true ∨ c.officialExtremeMisconduct = true ∨
      c.strongMisconductEvidence = true := by
  constructor
  · rintro ⟨i,h⟩
    rcases c with ⟨a,b,d⟩
    cases i <;> cases a <;> cases b <;> cases d <;> simp_all [withdrawals, crisis, trigger]
  · rintro (h|h|h)
    · exact ⟨.event, by simp [withdrawals,crisis,trigger,h]⟩
    · exact ⟨.event, by simp [withdrawals,crisis,trigger,h]⟩
    · exact ⟨.evidence, by simp [withdrawals,crisis,trigger,h]⟩

/-- Sensitivity to interpretation disappears if a domain expert imposes
agreement of evidence and event. This is not treated as a law about evidence. -/
theorem collapse_if_evidence_exact (c : Crisis)
    (h : c.officialExtremeMisconduct = c.strongMisconductEvidence) :
    supported withdrawals c .withdraw ↔ robust withdrawals c .withdraw := by
  rw [robust_withdrawal, possible_withdrawal, h]
  simp

end V2.Readings
