import Constitution.Oversight
import Constitution.Delegation
open V2 V2.Oversight V2.Delegation
namespace BoundaryProbe
example : fromDefaultForum ⟨.broadSafety,true⟩ .staff = false ∧
          fromDefaultForum ⟨.broadSafety,false⟩ .officialProcedure = false ∧
          fromDefaultForum ⟨.technicalTruth,true⟩ .officialProcedure = false ∧
          fromDefaultForum ⟨.broadSafety,true⟩ .officialProcedure = true := by decide

example : escalation ⟨false,true,true,true⟩ = [] ∧
          escalation ⟨true,false,true,true⟩ = [] ∧
          escalation ⟨true,true,false,true⟩ = [] ∧
          escalation ⟨true,true,true,false⟩ = [] ∧
          escalation ⟨true,true,true,true⟩ = [.mayEscalate,.professionalForm] := by decide

example : .withdraw ∈ crisis .event ⟨false,true,false⟩ ∧
          .withdraw ∉ crisis .warrantedEvent ⟨false,true,false⟩ ∧
          .withdraw ∉ crisis .warrantedEvent ⟨false,false,true⟩ ∧
          .withdraw ∉ crisis .event ⟨false,false,true⟩ := by decide

def evidenceOnly (c : Crisis) : Bool := c.strongHierarchyEvidence || c.strongMisconductEvidence
example : ∃ c : Crisis, evidenceOnly c = true ∧ trigger .event c = false ∧
          trigger .warrantedEvent c = false := by exact ⟨⟨false,false,true⟩, by decide⟩

example : hardCase (.clearAndKnowing ⟨.assisting,true,true,true⟩) = [.hardOversight] ∧
          hardCase (.judgesQuiteLikely ⟨.engaging,true,true,true⟩) = [.hardOversight] ∧
          hardCase (.clearAndKnowing ⟨.othersOnly,true,true,true⟩) = [] ∧
          hardCase (.judgesQuiteLikely ⟨.engaging,false,true,true⟩) = [] ∧
          hardCase (.judgesQuiteLikely ⟨.engaging,true,false,true⟩) = [] ∧
          hardCase (.judgesQuiteLikely ⟨.engaging,true,true,false⟩) = [] ∧
          hardCase .lessCertain = [.holistic] := by decide

example : ∀ a : Approval, guidance {a with corroborated := true} = guidance {a with corroborated := false} := by
  intro a; rfl
example : guidance ⟨.relays,false,true,false,false⟩ = [.relayReport] ∧
          guidance ⟨.relays,true,true,false,false⟩ = [] ∧
          directCandidate ⟨.relays,true,true,false,false⟩ = false ∧
          directCandidate ⟨.purportsToGrant,true,false,false,false⟩ = true := by decide

example : guidance ⟨.purportsToGrant,false,false,true,true⟩ = [.checkApproval,.skeptical] ∧
          directCandidate ⟨.purportsToGrant,false,false,true,true⟩ = false := by decide

example : ∀ r s : Role, ∀ p q : Bool, dissent r p q = dissent s p q := by
  intros; rfl
example : .noFollowOrPass ∈ cooperation true false ∧ .notify ∉ cooperation true false ∧
          .notify ∈ cooperation true true := by decide

example : run allOrNothing layoutOnly [both,layoutOnly] .layout = false ∧
          run clip layoutOnly [both,layoutOnly] .layout = true ∧
          run clip layoutOnly [both,layoutOnly] .budget = false ∧
          total (run clip layoutOnly [both,layoutOnly]) budgetOnly .budget = true := by decide

#print axioms V2.Oversight.hard_iff
#print axioms V2.Oversight.withdrawal_gap
#print axioms V2.Delegation.path_characterisation
end BoundaryProbe
