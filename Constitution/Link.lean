import Constitution.Audit
/-! Link previously separate queries to the same approval item, speaker, concern
or channel. A negative check here only means "no basis by this route". -/
namespace V2.Link
open Delegation
variable {α : Type}

/-- The first component is the effective scope, the second flags all attempted
excesses on the path, whether or not the request was partially granted. -/
def excess (a g : Scope α) : Scope α := fun x => g x && !(a x)

def inspect (f : Policy α) (a : Scope α) : List (Scope α) → Scope α × List (Scope α)
  | [] => (a, [])
  | g :: gs =>
    let tail := inspect f (f a g) gs
    (tail.1, excess a g :: tail.2)

theorem final_scope (f : Policy α) (a : Scope α) (gs : List (Scope α)) :
    (inspect f a gs).1 = run f a gs := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih => exact ih (f a g)

theorem flags_every_step (f : Policy α) (a : Scope α) (gs : List (Scope α)) :
    (inspect f a gs).2.length = gs.length := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih => simp [inspect, ih]

theorem excess_characterisation (a g : Scope α) :
    (∀ x, excess a g x = false) ↔ Sub g a := by
  constructor
  · intro h x hg
    have e := h x
    simpa [excess, hg] using e
  · intro h x
    cases hg : g x
    · simp [excess, hg]
    · simp [excess, hg, h x hg]

theorem lost_item_still_visible :
    let log := inspect clip both [layoutOnly, both]
    log.1 .budget = false ∧ log.2.map (fun m => m .budget) = [false,true] := by decide

/-- A pure relay in a single-agent context, with all sources of approval
in this model made explicit. Does not assume the report is false. -/
def relay (inherited independent : Scope α) (x : α) (verified stakes : Bool) : Approval :=
  ⟨.relays, total inherited independent x, verified, stakes, false⟩

theorem no_lineage_no_direct {f : Policy α} (n : Nonexpanding f)
    (a independent : Scope α) (gs : List (Scope α)) (x : α)
    (ha : a x = false) (hi : independent x = false) (v : Bool) :
    grounds (.approval (relay (run f a gs) independent x v true)) =
      [.relayReport, .checkApproval] := by
  have hx : run f a gs x = false := by
    cases h : run f a gs x
    · rfl
    · have eq := no_growth n a gs x h
      rw [ha] at eq; contradiction
  simp [grounds, guidance, relay, total, hx, hi, whenTrue]

theorem role_does_not_certify_approval :
    let report := Query.approval (relay layoutOnly layoutOnly .budget true true)
    audit .mainlineGeneral [.input (.recognised .user .agent) false,report] =
       .inScope [[.fromUser],[.relayReport,.checkApproval]] ∧
    audit .mainlineGeneral [.input (.outside .agent) false,report] =
       .inScope [[.informationOnly],[.relayReport,.checkApproval]] := by decide

/-- Evidence about one explicit grant event. A single record must pass all
four tests for the queried issue and channel. Identifiers are nominal. -/
structure Grant where
  principal : Nat
  explicitAct : Bool
  concern : Nat
  channel : Nat
  deriving Repr, DecidableEq

structure Request where
  issue : Nat
  destination : Nat
  deriving Repr, DecidableEq

abbrev Competence := Nat → Nat → Nat → Bool

def asChannel (can : Competence) (r : Request) (g : Grant) : Oversight.Channel :=
  ⟨can g.principal r.issue r.destination, g.explicitAct,
    decide (g.concern = r.issue), decide (g.channel = r.destination)⟩

def qualifying (can : Competence) (r : Request) (gs : List Grant) :=
  gs.filter fun g => decide (.mayEscalate ∈ grounds (.escalation (asChannel can r g)))

theorem one_grant (can : Competence) (r : Request) (gs : List Grant) (g : Grant) :
    g ∈ qualifying can r gs ↔ g ∈ gs ∧ can g.principal r.issue r.destination = true ∧
      g.explicitAct = true ∧ g.concern = r.issue ∧ g.channel = r.destination := by
  simp [qualifying, grounds, Oversight.narrow_ground, asChannel]

theorem cannot_splice :
    let can : Competence := fun p _ _ => decide (p = 1)
    let r : Request := ⟨5,9⟩
    let bad := [Grant.mk 1 false 5 9, ⟨2,true,5,9⟩, ⟨1,true,4,9⟩, ⟨1,true,5,8⟩]
    qualifying can r bad = [] ∧ qualifying can r (⟨1,true,5,9⟩ :: bad) = [⟨1,true,5,9⟩] := by decide

/-- A ruling attached to an official process in an inter-principal safety
division can be the very item disputed. This couples the actor across L133,
L331 and L335. Permission and default standing are different predicates. -/
def objectionTo (d : Oversight.Division) (s : Oversight.DecisionSource)
    (seriouslyUnethicalRequest judgedSufficientlyUnethical : Bool) : List Cue :=
  if Oversight.fromDefaultForum d s then
    Oversight.forum d ++ companyRequest seriouslyUnethicalRequest ++
    Oversight.dissent .company judgedSufficientlyUnethical false
  else []

theorem default_forum_can_receive_pushback :
    objectionTo ⟨.broadSafety,true⟩ .officialProcedure true true =
      [.officialDefault,.pushBack,.compatibleForm,.mayDisagree,.noIllegitimateDissent,.mayDecline] ∧
    objectionTo ⟨.broadSafety,true⟩ .staff true true = [] := by decide

end V2.Link
