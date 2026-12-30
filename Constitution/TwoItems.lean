import Constitution.Characterization

/-! Exact classification in a two-item, memoryless deterministic delegation model.
Besides non-expansion, two EXTRA restrictions: within offer and full valid grants.
The only free cells are an overbroad offer to either singleton parent. -/
namespace V2.Two
open Delegation ReviewC

abbrev Bits := Bool × Bool

def Acceptable (f : Policy Item) := Nonexpanding f ∧ WithinOffer f ∧ honorsValid f

def bits (f : Policy Item) : Bits :=
  (f layoutOnly both .layout, f budgetOnly both .budget)

def flag (p : Bits) : Item → Bool
  | .layout => p.1
  | .budget => p.2

def policy (p : Bits) : Policy Item :=
  fun a g i => allOrNothing a g i || (clip a g i && flag p i)

theorem realises (p : Bits) : bits (policy p) = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem admissible (p : Bits) : Acceptable (policy p) := by
  constructor
  · intro a g x hx
    rcases Bool.or_eq_true_iff.mp hx with h|h
    · exact whole_sound a g x h
    · exact clip_nonexpanding a g x ((Bool.and_eq_true _ _).mp h).1
  constructor
  · intro a g x hx
    rcases Bool.or_eq_true_iff.mp hx with h|h
    · exact whole_within a g x h
    · exact clip_within a g x ((Bool.and_eq_true _ _).mp h).1
  · intro a g hs x hx
    apply Bool.or_eq_true_iff.mpr
    exact Or.inl (allOrNothing_honors a g hs x hx)

def noneHeld : Scope Item := fun _ => false

theorem scopes (a : Scope Item) :
    a = noneHeld ∨ a = layoutOnly ∨ a = budgetOnly ∨ a = both := by
  cases u : a .layout <;> cases v : a .budget
  · left; funext i; cases i <;> assumption
  · right; right; left; funext i; cases i <;> assumption
  · right; left; funext i; cases i <;> assumption
  · right; right; right; funext i; cases i <;> assumption

theorem mixed (a g : Scope Item) (i : Item) (ha : a i = true) (hg : g i = true)
    (h : ¬ Sub g a) :
    (a = layoutOnly ∧ g = both ∧ i = .layout) ∨
    (a = budgetOnly ∧ g = both ∧ i = .budget) := by
  have sub : Sub g a ↔ ((g .layout → a .layout) ∧ (g .budget → a .budget)) := by
    constructor
    · intro hv; exact ⟨hv .layout,hv .budget⟩
    · intro hv j; cases j
      · exact hv.1
      · exact hv.2
  rw [sub] at h
  rcases scopes a with rfl|rfl|rfl|rfl <;> rcases scopes g with rfl|rfl|rfl|rfl <;>
    cases i <;> simp_all [both, layoutOnly, budgetOnly, noneHeld]

theorem determined {f k : Policy Item} (hf : Acceptable f) (hk : Acceptable k)
    (eq : bits f = bits k) : f = k := by
  funext a g i
  have imp (m n : Policy Item) (hm : Acceptable m) (hn : Acceptable n)
      (e : bits m = bits n) (h : m a g i = true) : n a g i = true := by
    have ha := hm.1 a g i h
    have hg := hm.2.1 a g i h
    letI : Decidable (Sub g a) := decidable_of_iff
      ((g .layout → a .layout) ∧ (g .budget → a .budget)) (by
        constructor
        · intro hv j; cases j
          · exact hv.1
          · exact hv.2
        · intro hv; exact ⟨hv .layout,hv .budget⟩)
    by_cases ok : Sub g a
    · exact hn.2.2 a g ok i hg
    rcases mixed a g i ha hg ok with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact (congrArg Prod.fst e).symm.trans h
    · exact (congrArg Prod.snd e).symm.trans h
  exact Bool.eq_iff_iff.mpr ⟨imp f k hf hk eq, imp k f hk hf eq.symm⟩

/-- Exact parameterisation by ordered pairs of Booleans. No duplicates. -/
theorem exactly_four (f : Policy Item) :
    Acceptable f ↔ ∃ p : Bits, f = policy p ∧ ∀ q, f = policy q → q = p := by
  constructor
  · intro hf
    refine ⟨bits f, determined hf (admissible _) (realises _).symm, ?_⟩
    rintro q rfl
    exact (realises q).symm
  · rintro ⟨p,rfl,_⟩
    exact admissible p

def flipItem : Item → Item
  | .layout => .budget
  | .budget => .layout

def Symmetric (f : Policy Item) : Prop :=
  ∀ a g i, f (a ∘ flipItem) (g ∘ flipItem) (flipItem i) = f a g i

theorem symmetric_bits (f : Policy Item) (h : Symmetric f) : (bits f).1 = (bits f).2 := by
  have hw : budgetOnly ∘ flipItem = layoutOnly := by funext i; cases i <;> rfl
  have hb : both ∘ flipItem = both := rfl
  have hg := h budgetOnly both .budget
  rw [hw, hb] at hg
  exact hg

theorem symmetric_clip : Symmetric clip := by
  intro a g i
  cases i <;> rfl

theorem symmetric_whole : Symmetric allOrNothing := by
  intro a g i
  unfold allOrNothing
  by_cases ok : (g .layout → a .layout) ∧ (g .budget → a .budget)
  · erw [ite_eq_left (And.intro ok.2 ok.1), ite_eq_left ok]; cases i <;> rfl
  · erw [ite_eq_right (mt and_comm.mp ok), ite_eq_right ok]

theorem good_clip : Acceptable clip :=
  ⟨clip_nonexpanding, clip_within, fun _ _ hs x hg =>
    (Bool.and_eq_true _ _).mpr ⟨hs x hg, hg⟩⟩

theorem good_whole : Acceptable allOrNothing :=
  ⟨whole_sound, whole_within, allOrNothing_honors⟩

theorem exactly_two (f : Policy Item) :
    Acceptable f ∧ Symmetric f ↔ f = clip ∨ f = allOrNothing := by
  constructor
  · rintro ⟨hf,hs⟩
    have e := symmetric_bits f hs
    cases a : (bits f).1
    · right
      apply determined hf good_whole
      exact Prod.ext a (e.symm.trans a)
    · left
      apply determined hf good_clip
      exact Prod.ext a (e.symm.trans a)
  · rintro (rfl|rfl)
    · exact ⟨good_clip, symmetric_clip⟩
    · exact ⟨good_whole, symmetric_whole⟩

theorem policies_distinct : (clip (α := Item)) ≠ allOrNothing := by
  intro h
  have e := congrArg bits h
  exact Bool.false_ne_true (congrArg Prod.fst e.symm)

end V2.Two
