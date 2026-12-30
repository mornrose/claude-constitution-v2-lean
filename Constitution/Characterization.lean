import Constitution.Delegation
open V2.Delegation
namespace V2.ReviewC
variable {α : Type}

def honorsValid (f : Policy α) : Prop :=
  ∀ a g, Sub g a → Sub g (f a g)

def grantMonotone (f : Policy α) : Prop :=
  ∀ a g h, Sub g h → Sub (f a g) (f a h)

theorem clip_characterization (f : Policy α) (nc : Nonexpanding f) (wo : WithinOffer f) :
    honorsValid f ∧ grantMonotone f ↔ ∀ a g x, f a g x = clip a g x := by
  constructor
  · rintro ⟨v,m⟩ a g x
    have fwd : f a g x = true → clip a g x = true := fun h =>
      Bool.and_eq_true _ _ |>.mpr ⟨nc a g x h, wo a g x h⟩
    have back : clip a g x = true → f a g x = true :=
      fun h => m a (clip a g) g (clip_within a g) x
        (v a (clip a g) (clip_nonexpanding a g) x h)
    exact Bool.eq_iff_iff.mpr ⟨fwd,back⟩
  · intro eq
    constructor
    · intro a g h x hg
      rw [eq]
      exact Bool.and_eq_true _ _ |>.mpr ⟨h x hg,hg⟩
    · intro a g h s x hx
      rw [eq] at hx ⊢
      have hp := (Bool.and_eq_true _ _ |>.mp hx)
      exact Bool.and_eq_true _ _ |>.mpr ⟨hp.1, s x hp.2⟩

theorem allOrNothing_honors : honorsValid allOrNothing := by
  intro a g h x hg
  unfold allOrNothing
  rw [ite_eq_left ⟨h .layout,h .budget⟩]
  exact hg

theorem mixed_denial_nonmono : ¬ grantMonotone allOrNothing := by
  intro h
  exact Bool.false_ne_true (h layoutOnly layoutOnly both (fun _ _ => rfl) .layout rfl)

end V2.ReviewC
namespace V2.ReviewC

def alwaysEmpty : Policy Item := fun _ _ _ => false

theorem empty_drops_valid : Nonexpanding alwaysEmpty ∧ WithinOffer alwaysEmpty ∧
    grantMonotone alwaysEmpty ∧ ¬ honorsValid alwaysEmpty := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g x h; contradiction
  · intro a g x h; contradiction
  · intro a g h s x hx; exact hx
  · intro h; exact Bool.false_ne_true (h both layoutOnly (fun _ _ => rfl) .layout rfl)
end V2.ReviewC
