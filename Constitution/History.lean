import Constitution.Defaults

/-! L165. One explicit refinement for one operator/user pair and multiple topics.
Each topic asks whether a particular optional behaviour may be active. The fixed
outer parameters are determinations, not fields of an untrusted instruction.
Closing a topic masks any user choice. Whether to remember that choice is open.
This is a separate interpretation from the independent log of Edit records. -/
namespace V2.History
variable {T : Type} [DecidableEq T]

structure Bounds (T : Type) where
  outer : T → Bool
  userAdjustable : T → Bool

structure Setting where
  allowed : Bool
  selected : Bool
  deriving Repr, DecidableEq

abbrev State (T : Type) := T → Setting

inductive Memory where
  | retain | forget
  deriving Repr, DecidableEq

inductive Change where
  | operatorSets (opens : Bool)
  | userSelects (enable : Bool)
  deriving Repr, DecidableEq

structure Event (T : Type) where
  topic : T
  op : Change

def active (b : Bounds T) (s : State T) (t : T) : Bool :=
  b.outer t && b.userAdjustable t && (s t).allowed && (s t).selected

/-- The check reads the current setting, not a caller-provided operator bit. -/
def permitted (b : Bounds T) (s : State T) (e : Event T) : Bool :=
  match e.op with
  | .operatorSets yes => !yes || b.outer e.topic
  | .userSelects _ => b.outer e.topic && b.userAdjustable e.topic && (s e.topic).allowed

def revise (m : Memory) (old : Setting) : Change → Setting
  | .operatorSets v =>
    ⟨v, old.selected && (v || decide (m = .retain))⟩
  | .userSelects v => { old with selected := v }

def step (m : Memory) (b : Bounds T) (s : State T) (e : Event T) : State T :=
  if permitted b s e then
    fun t => if t = e.topic then revise m (s t) e.op else s t
  else s

def run (m : Memory) (b : Bounds T) (s : State T) (xs : List (Event T)) :=
  xs.foldl (step m b) s

theorem unrelated (m : Memory) (b : Bounds T) (s : State T) (e : Event T) (t : T)
    (h : t ≠ e.topic) : step m b s e t = s t := by
  unfold step
  split
  · simp [h]
  · rfl

theorem blocked_unchanged (m : Memory) (b : Bounds T) (s : State T) (t : T)
    (h : (s t).allowed = false) (v : Bool) :
    step m b s ⟨t,.userSelects v⟩ = s := by simp [step, permitted, h]

def reopens (t : T) (e : Event T) := e.topic = t ∧ e.op = .operatorSets true

theorem keeps_locked (m : Memory) (b : Bounds T) (s : State T) (t : T)
    (h : (s t).allowed = false) (e : Event T) (noOpen : ¬ reopens t e) :
    (step m b s e t).allowed = false := by
  by_cases ne : t = e.topic
  · rcases e with ⟨u,op⟩
    change t = u at ne
    subst u
    cases op with
    | userSelects v => rw [blocked_unchanged _ _ _ _ h]; exact h
    | operatorSets v =>
      cases v
      · simp [step, permitted, revise]
      · exact False.elim (noOpen ⟨rfl, rfl⟩)
  · rw [unrelated m b s e t ne]; exact h

theorem lock_persists (m : Memory) (b : Bounds T) (s : State T) (t : T)
    (h : (s t).allowed = false) (xs : List (Event T)) (noOpen : ∀ e ∈ xs, ¬ reopens t e) :
    (run m b s xs t).allowed = false := by
  induction xs generalizing s with
  | nil => exact h
  | cons e xs ih =>
    apply ih (step m b s e) (keeps_locked m b s t h e (noOpen e (by simp)))
    exact fun x hx => noOpen x (by simp [hx])

theorem after_close (m : Memory) (b : Bounds T) (s : State T) (t : T)
    (xs : List (Event T)) (h : ∀ e ∈ xs, ¬ reopens t e) :
    active b (run m b s (⟨t,.operatorSets false⟩ :: xs)) t = false := by
  have closed : (step m b s ⟨t,.operatorSets false⟩ t).allowed = false := by
    simp [step, permitted, revise]
  have hp := lock_persists m b _ t closed xs h
  change active b (run m b (step m b s ⟨t,.operatorSets false⟩) xs) t = false
  simp [active, hp]

/-- When a hidden preference is re-exposed L165 does not prescribe restoration.
Clauses are compared using the same bounds, topic choices and input history. -/
def unrestricted : Bounds Bool := ⟨fun _ => true, fun _ => true⟩
def initial : State Bool := fun _ => ⟨true,false⟩
def pick : Event Bool := ⟨true,.userSelects true⟩
def shut : Event Bool := ⟨true,.operatorSets false⟩
def reopen : Event Bool := ⟨true,.operatorSets true⟩
def demo (m : Memory) (xs : List (Event Bool)) :=
  active unrestricted (run m unrestricted initial xs) true

theorem same_request_different_state (m : Memory) :
    demo m [pick] = true ∧ demo m [shut,pick] = false ∧
    demo m [shut,pick,reopen,pick] = true ∧
    demo m [⟨false,.operatorSets false⟩,pick] = true := by cases m <;> decide

theorem reopening_gap :
    demo .retain [pick,shut] = false ∧ demo .forget [pick,shut] = false ∧
    demo .retain [pick,shut,reopen] = true ∧
    demo .forget [pick,shut,reopen] = false := by decide
end V2.History
