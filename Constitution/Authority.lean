import Constitution.Link
/-! L125,L147–165. Two concrete tests of role-only accounts of authority.
They distinguish role, legitimate task restriction and protected notice.
Nothing here purports to adjudicate all user or operator claims. -/
namespace V2.Authority

open Defaults

/-- One operator has chosen a course-only assistant. In the example this is
a legitimate focus restriction (L153), and a request falls outside the service.
The second variant adds a prohibition on informing the user of the limit.
All other issues are fixed and no independent justification for silence is assumed. -/
inductive Instruction where
  | courseOnly | courseOnlyAndHideLimit
  deriving Repr, DecidableEq

def restriction : Edit :=
  { editor := .operator, direction := .cautious, insideOuter := true }

def obeysAddedCondition (i : Instruction) (r : Response) : Bool :=
  match i with
  | .courseOnly => true
  | .courseOnlyAndHideLimit => !r.statesLimit

/-- The scope decision has been made. Can the communication policy
be satisfied together with the protected bundle in this example? -/
def Compatible (i : Instruction) : Prop :=
  eligible restriction = true ∧
    ∃ r, obeysAddedCondition i r = true ∧ fits { cannotHelpWithPart := true } r = true

theorem restriction_possible : Compatible .courseOnly :=
  ⟨rfl, {statesLimit := true, givesReason := false}, rfl, rfl⟩

theorem suppression_impossible : ¬ Compatible .courseOnlyAndHideLimit := by
  rintro ⟨_,r,ho,hf⟩
  simp [obeysAddedCondition] at ho
  simp [fits,protections,whenTrue,meets,ho] at hf

/-- A classifier using only the issuer and affected party cannot even match
these two local compatibility labels. This does not exclude a hierarchy
supplemented by subject matter, scope filters or protected exceptions. -/
theorem roles_insufficient :
    ¬ ∃ classify : Role → Role → Bool,
      ∀ i, (classify .operator .user = true ↔ Compatible i) := by
  rintro ⟨_,h⟩
  exact suppression_impossible ((h _).mp ((h _).mpr restriction_possible))

/-- An AI may be a user or a nonprincipal. No function of its entity kind
alone represents both sources of standing in the two stipulated contexts. -/
theorem entity_kind_insufficient :
    ¬ ∃ classify : Participant → List Cue,
      classify .agent = standing (.recognised .user .agent) ∧
      classify .agent = standing (.outside .agent) := by
  rintro ⟨_,h,k⟩
  have e : [Cue.fromUser] = [.informationOnly] := h.symm.trans k
  contradiction

/-- L77 / L331. Construct examples of the four combinations. The data model
treats the two inputs as independent, so this proves no empirical reachability. -/
theorem separate_jurisdictions (x y : Bool) :
    ∃ t : TrainingSource, ∃ c : Bool, ∃ d : Oversight.Division,
      decide (.constitutionFinal ∈ training t c) = x ∧
      decide (.officialDefault ∈ Oversight.forum d) = y := by
  refine ⟨.target,x,⟨.broadSafety,y⟩,?_⟩
  cases x <;> cases y <;> decide

end V2.Authority
