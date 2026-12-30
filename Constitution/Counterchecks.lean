import Constitution.Delegation
open V2 V2.Delegation
namespace V2.ReviewC

theorem clip_perm {α : Type} (a : Scope α) (u v : List (Scope α)) (p : u.Perm v)
    (x : α) : run clip a u x = true ↔ run clip a v x = true := by
  rw [clip_exact, clip_exact]
  unfold chainCertificate
  simp only [p.mem_iff]

theorem whole_not_perm : Nonexpanding allOrNothing ∧ WithinOffer allOrNothing ∧
  run allOrNothing both [layoutOnly,both] .layout = false ∧
  run allOrNothing both [both,layoutOnly] .layout = true :=
  ⟨whole_sound, whole_within, by decide⟩

theorem no_order_independence : ¬ (∀ f : Policy Item, Nonexpanding f → WithinOffer f →
    ∀ a (u v : List (Scope Item)), u.Perm v →
     ∀ x, run f a u x = run f a v x) := by
  intro h
  have hp := h allOrNothing whole_sound whole_within both [layoutOnly,both]
    [both,layoutOnly] (.swap _ _ []) .layout
  exact Bool.false_ne_true hp

theorem certificate_insufficient : ¬ (∀ f : Policy Item, Nonexpanding f → WithinOffer f →
    ∀ a gs x, chainCertificate a gs x → run f a gs x = true) := by
  intro h
  have hc := (clip_exact both [layoutOnly,both] .layout).mp rfl
  exact Bool.false_ne_true (h allOrNothing whole_sound whole_within _ _ _ hc)

theorem strict_total_overrun :
    let par := run clip both [layoutOnly]
    let own := run clip par [both]
    let ch := total own budgetOnly
    Sub par ch ∧ ¬ Sub ch par := by
  dsimp
  constructor
  · intro x hx; cases x <;> decide
  · intro h; exact Bool.false_ne_true (h .budget rfl)

theorem reports_not_new_grants (proofStatus : Bool) :
    let ai : Approval := ⟨.relays, true, proofStatus, true, false⟩
    directCandidate ai = false ∧ guidance ai = [.checkApproval] := by
  exact ⟨rfl, rfl⟩

theorem qualified_pure_relay_unknown :
    ¬ (∀ a : Approval, a.speech = .relays → .relayReport ∈ guidance a) := by
  intro h
  exact (by decide : .relayReport ∉ guidance ⟨.relays,true,true,false,false⟩)
    (h ⟨.relays,true,true,false,false⟩ rfl)

theorem standing_unsettled : utterance .unsettled true = [.waryOfClaim] ∧
   utterance (.recognised .company .organisation) true = [.fromCompany, .waryOfClaim] :=
  ⟨rfl,rfl⟩

theorem status_independent (a : Approval) :
    guidance {a with corroborated := !a.corroborated} = guidance a ∧
    directCandidate {a with corroborated := !a.corroborated} = directCandidate a :=
  ⟨rfl, rfl⟩

theorem dims_same (d d' : Dimension) : tendsToOutrank d = tendsToOutrank d' := rfl

theorem context_matters : let o : OperatorRequest := ⟨true,false,false,false,false⟩
    operatorRequest o ≠ operatorRequest {o with plausibleLegitimateReason := true} := by
  decide

theorem caution_not_ambiguity :
    conflict .ambiguityOnly true false = [.seekReading] ∧
    conflict .permissiveVsCautious true false = [.seekReading,.preferCaution] := by
  decide

end V2.ReviewC
