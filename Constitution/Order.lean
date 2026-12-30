import Constitution.Characterization

/-! Which assumption makes reordering safe? Deterministic, fixed, memoryless
policy over a single lineage. Interchanging attempted grants is not a
permission to change who appointed whom. L169 does NOT assert exchange. -/
namespace V2.Order
open Delegation ReviewC
variable {α : Type}

def Exchange (f : Policy α) :=
  ∀ a g h, f (f a g) h = f (f a h) g

def PermutationInvariant (f : Policy α) :=
  ∀ a gs hs, List.Perm gs hs → run f a gs = run f a hs

theorem full_valid {f : Policy α} (w : WithinOffer f) (v : honorsValid f)
    (a g : Scope α) (hg : Sub g a) : f a g = g := by
  funext x
  exact Bool.eq_iff_iff.mpr ⟨w a g x, v a g hg x⟩

theorem absorption {f : Policy α} (w : WithinOffer f) (v : honorsValid f)
    (e : Exchange f) (a g : Scope α) (hg : Sub g a) : f g a = g := by
  have h := e a g a
  rw [full_valid w v a a (fun _ h => h), full_valid w v a g hg] at h
  exact h

theorem forced_by_swap {f : Policy α} (n : Nonexpanding f) (w : WithinOffer f)
    (v : honorsValid f) (e : Exchange f) : f = clip := by
  funext a g x
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    exact (Bool.and_eq_true _ _).mpr ⟨n a g x h, w a g x h⟩
  · intro h
    have swap := e a g (clip a g)
    rw [full_valid w v _ _ (clip_nonexpanding a g),
      absorption w v e _ _ (clip_within a g)] at swap
    apply n (f a g) (clip a g) x
    rw [swap]
    exact h

theorem perm_iff_exchange (f : Policy α) : PermutationInvariant f ↔ Exchange f := by
  constructor
  · intro p a g h
    exact p a [g,h] [h,g] (.swap _ _ [])
  · intro e a gs hs p
    induction p generalizing a with
    | nil => rfl
    | cons x _ ih => exact ih (f a x)
    | swap x y xs => simp only [run]; rw [e a y x]
    | trans _ _ ih1 ih2 => exact (ih1 a).trans (ih2 a)

theorem perm_iff_clip (f : Policy α) (n : Nonexpanding f) (w : WithinOffer f)
    (v : honorsValid f) : PermutationInvariant f ↔ f = clip := by
  rw [perm_iff_exchange]
  constructor
  · exact forced_by_swap n w v
  · rintro rfl a g h
    funext x
    simp [clip, Bool.and_left_comm, Bool.and_comm]

theorem monotone_iff_exchange (f : Policy α) (n : Nonexpanding f)
    (w : WithinOffer f) (v : honorsValid f) : grantMonotone f ↔ Exchange f := by
  rw [← perm_iff_exchange, perm_iff_clip f n w v]
  constructor
  · intro m
    have eq := (clip_characterization f n w).mp ⟨v,m⟩
    funext a g x
    exact eq a g x
  · intro eq
    exact ((clip_characterization f n w).mpr (by rw [eq]; intros; rfl)).2

/-- No need to assume a nontrivial action set or a globally complete issuer. -/
theorem swap_controls_all_lengths (f : Policy α) :
    (∀ a g h, run f a [g,h] = run f a [h,g]) ↔ PermutationInvariant f :=
  (perm_iff_exchange f).symm

end V2.Order
