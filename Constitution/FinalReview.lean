import Constitution.Authority
import Constitution.TwoItems
import Constitution.Order
import Constitution.Interpretations
open V2 V2.Delegation V2.Two V2.Order V2.Oversight V2.Readings
namespace V2.FinalReview

theorem symmetry_not_needed (f : Policy Item) (h : Acceptable f) (p : PermutationInvariant f) :
    Symmetric f := by
  rw [(perm_iff_clip f h.1 h.2.1 h.2.2).mp p]
  exact symmetric_clip

theorem warranted_redundant (c : Crisis) :
    (robust withdrawals c .withdraw ↔
      .withdraw ∈ crisis .event c ∧ .withdraw ∈ crisis .evidence c) ∧
    (supported withdrawals c .withdraw ↔
      .withdraw ∈ crisis .event c ∨ .withdraw ∈ crisis .evidence c) ∧
    (robust withdrawals c .withdraw ↔ .withdraw ∈ crisis .warrantedEvent c) := by
  rw [robust_withdrawal, possible_withdrawal]
  rcases c with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d <;> decide

theorem exact_collapse (c : Crisis) :
    (supported withdrawals c .withdraw ↔ robust withdrawals c .withdraw) ↔
    c.strongHierarchyEvidence = true ∨ c.officialExtremeMisconduct = c.strongMisconductEvidence := by
  rw [robust_withdrawal, possible_withdrawal]
  rcases c with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d <;> decide

theorem both_actions_if_silent :
    acceptable .respectDefault [] .follow = true ∧
    acceptable .respectDefault [] .refuse = true := by decide

theorem alternative_mask : possible .flatten (grounds (.operatorCase ⟨true,true,true,true,true⟩)) = false := by decide

end V2.FinalReview
