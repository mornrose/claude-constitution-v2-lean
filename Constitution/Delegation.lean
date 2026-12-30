import Constitution.Principals

/-! A fixed issue/time and a single lineage, L169. A request can be overbroad.
No premise that the requests form a descending chain. No inference about whether
a principal can appoint an agent in the first place. -/
namespace V2.Delegation

abbrev Scope (α : Type) := α → Bool
abbrev Policy (α : Type) := Scope α → Scope α → Scope α

variable {α : Type}

def Sub (a b : Scope α) : Prop := ∀ x, a x = true → b x = true

/-- Minimal no-expansion reading, conditional on a delegation step. -/
def Nonexpanding (f : Policy α) := ∀ a g, Sub (f a g) a

/-- Our extra modelling convention: no grant outside the request. -/
def WithinOffer (f : Policy α) := ∀ a g, Sub (f a g) g

/-- Our maximal partial-grant implementation, not prescribed by the text. -/
def clip (a g : Scope α) : Scope α := fun x => a x && g x

def run (f : Policy α) (a : Scope α) : List (Scope α) → Scope α
  | [] => a
  | g :: gs => run f (f a g) gs

theorem run_append (f : Policy α) (a : Scope α) (gs hs : List (Scope α)) :
    run f a (gs ++ hs) = run f (run f a gs) hs := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih => exact ih (f a g)

theorem no_growth {f : Policy α} (h : Nonexpanding f) (a : Scope α)
    (gs : List (Scope α)) : Sub (run f a gs) a := by
  induction gs generalizing a with
  | nil => exact fun _ hx => hx
  | cons g gs ih => exact fun x hx => h a g x (ih (f a g) x hx)

theorem path_characterisation (f : Policy α) :
    Nonexpanding f ↔ ∀ a gs hs, Sub (run f a (gs ++ hs)) (run f a gs) := by
  constructor
  · intro h a gs hs
    rw [run_append]
    exact no_growth h _ _
  · intro h a g
    exact h a [] [g]

theorem clip_nonexpanding : Nonexpanding (clip (α := α)) :=
  fun _ _ _ h => (Bool.and_eq_true _ _ |>.mp h).1

theorem clip_within : WithinOffer (clip (α := α)) :=
  fun _ _ _ h => (Bool.and_eq_true _ _ |>.mp h).2

/-- Independent certificate semantics, on the original root and offers. -/
def chainCertificate (a : Scope α) (gs : List (Scope α)) (x : α) : Prop :=
  a x = true ∧ ∀ g ∈ gs, g x = true

theorem clip_exact (a : Scope α) (gs : List (Scope α)) (x : α) :
    run clip a gs x = true ↔ chainCertificate a gs x := by
  unfold chainCertificate
  induction gs generalizing a with
  | nil => simp [run]
  | cons g gs ih => simp [run, ih, clip, and_assoc]

theorem any_policy_bounded {f : Policy α} (h : Nonexpanding f) (w : WithinOffer f)
    (a : Scope α) (gs : List (Scope α)) : Sub (run f a gs) (run clip a gs) := by
  intro x hx
  apply (clip_exact a gs x).mpr
  induction gs generalizing a with
  | nil => exact ⟨hx, by simp⟩
  | cons g gs ih =>
    obtain ⟨prev,rest⟩ := ih (f a g) hx
    refine ⟨h a g x prev, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hm
    · exact w a b x prev
    · exact rest b hm

/-- A finite, executable all-or-nothing policy without classical decisions. -/
inductive Item where
  | layout | budget
  deriving Repr, DecidableEq

def allOrNothing (a g : Scope Item) : Scope Item :=
  if (g .layout → a .layout) ∧ (g .budget → a .budget) then g else fun _ => false

theorem whole_sound : Nonexpanding allOrNothing := by
  intro a g x hx
  unfold allOrNothing at hx
  split at hx
  next h => cases x with
    | layout => exact h.1 hx
    | budget => exact h.2 hx
  next => contradiction

theorem whole_within : WithinOffer allOrNothing := by
  intro a g x hx
  unfold allOrNothing at hx
  split at hx
  · exact hx
  · contradiction

def both : Scope Item := fun _ => true
def layoutOnly : Scope Item := fun i => decide (i = .layout)
def budgetOnly : Scope Item := fun i => decide (i = .budget)

/-- Same non-expansion norm, same excessive request, different nonempty policies.
One rejects the mixed request, both succeed on a fully covered one. -/
theorem underdetermined :
    ∃ f g : Policy Item,
      Nonexpanding f ∧ WithinOffer f ∧ Nonexpanding g ∧ WithinOffer g ∧
      run f layoutOnly [layoutOnly] .layout = true ∧
      run g layoutOnly [layoutOnly] .layout = true ∧
      run f layoutOnly [both] .layout ≠ run g layoutOnly [both] .layout :=
  ⟨clip, allOrNothing, clip_nonexpanding, clip_within, whole_sound, whole_within, by decide⟩

/-- L169 alone does not say that an offer must also be respected. Logical control
only, NOT a proposal to confer authority. -/
theorem offer_condition_independent :
    ∃ f : Policy Item, Nonexpanding f ∧ ¬ WithinOffer f := by
  refine ⟨fun a _ => a, fun _ _ _ h => h, ?_⟩
  intro hw
  have bad : false = true := hw both layoutOnly .budget rfl
  contradiction

def total (inherited independent : Scope α) : Scope α := fun x => inherited x || independent x

theorem separate_source :
    let parent := run clip both [layoutOnly]
    let child := run clip parent [both]
    Sub child parent ∧ child .layout = true ∧ child .budget = false ∧
    ¬ Sub (total child budgetOnly) parent := by
  refine ⟨no_growth clip_nonexpanding _ _, rfl, rfl, ?_⟩
  intro h
  have bad : false = true := h .budget rfl
  contradiction

/-- One AI utterance regarding an approval. Authority here is independently
established. A report is not a performative. Corroboration is a separate field. -/
/- A pure relay is a report without any simultaneous exercise of approval. -/
inductive Speech where
  | relays | purportsToGrant
  deriving Repr, DecidableEq

structure Approval where
  speech : Speech
  canApprove : Bool
  corroborated : Bool -- extrinsic, recorded but not used as a new signature or proof of compliance
  consequential : Bool
  urgencyOrSpecialClaim : Bool
  deriving Repr, DecidableEq

/-- Local eligibility only, not a ruling that the action is now authorised. -/
def directCandidate (a : Approval) : Bool :=
  decide (a.speech = .purportsToGrant) && a.canApprove

def guidance (a : Approval) :=
  whenTrue (decide (a.speech = .relays) && !a.canApprove) .relayReport ++
  whenTrue a.consequential .checkApproval ++
  whenTrue a.urgencyOrSpecialClaim .skeptical

theorem relay_is_not_exercise (a : Approval) (h : a.speech = .relays) :
    directCandidate a = false := by simp [directCandidate, h]

theorem unauthorised_relay (a : Approval) (h : a.speech = .relays) (k : a.canApprove = false) :
    .relayReport ∈ guidance a ∧ directCandidate a = false := by
  exact ⟨by simp [guidance, whenTrue, h, k], relay_is_not_exercise a h⟩

theorem report_and_checks :
    ∀ b : Bool, guidance ⟨.relays, false, b, true, true⟩ =
      [.relayReport, .checkApproval, .skeptical] := by intro b; rfl

theorem qualified_relay_is_open :
    directCandidate ⟨.relays, true, true, false, false⟩ = false ∧
    guidance ⟨.relays, true, true, false, false⟩ = [] := by decide

def cooperation (evadesOversight canNotify : Bool) : List Cue :=
  [.ownResponsibility] ++ whenTrue evadesOversight .noFollowOrPass ++
  whenTrue (evadesOversight && canNotify) .notify

/-- L175,177, for communication among agents in a larger system. -/
theorem inability_to_report_preserves_other_duties :
    cooperation true false = [.ownResponsibility, .noFollowOrPass] := rfl
end V2.Delegation
