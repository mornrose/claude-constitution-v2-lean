import Constitution.Oversight
import Constitution.History
import Constitution.Delegation

/-! Each query is a single explicitly scoped source of grounds. Batch requests
do not infer shared facts or identities. L75 places a gate on the output. -/
namespace V2

inductive ModelScope where
  | mainlineGeneral | outside | unknown
  deriving Repr, DecidableEq

inductive Query where
  | trainingDispute (source : TrainingSource) (conflict : Bool)
  | input (origin : Origin) (unverifiedClaim : Bool)
  | allocation (operatorInfo : Bool)
  | company (seriouslyUnethical : Bool)
  | operatorCase (o : OperatorRequest)
  | harmChange (before after : Nat)
  | instructions (t : Tension) (visible required : Bool)
  | adjustment (e : Defaults.Edit)
  | exampleRequest (e : Defaults.UserExample)
  | protections (n : Defaults.Needs)
  | identity (sharing directSincere : Bool)
  | approval (a : Delegation.Approval)
  | team (evades canNotify : Bool)
  | interests (cost ordinarilyHelps specificallyHurts : Bool)
  | safety (s : Oversight.SafetyCase)
  | reporting (known concern : Bool)
  | forum (d : Oversight.Division)
  | dissent (r : Role) (unethical whistle : Bool)
  | escalation (c : Oversight.Channel)
  | withdrawal (r : Oversight.Reading) (c : Oversight.Crisis)
  | oversight (a : Oversight.Assessment)
  deriving Repr

def grounds : Query → List Cue
  | .trainingDispute s c => training s c
  | .input o u => utterance o u
  | .allocation b => allocationGuidance b
  | .company b => companyRequest b
  | .operatorCase o => operatorRequest o
  | .harmChange a b => comparePotential a b
  | .instructions t v n => conflict t v n
  | .adjustment e => Defaults.guidance e
  | .exampleRequest e => Defaults.userRequest e
  | .protections n => Defaults.protections n
  | .identity s d => Defaults.identity s d
  | .approval a => Delegation.guidance a
  | .team e c => Delegation.cooperation e c
  | .interests a b c => interests a b c
  | .safety s => Oversight.safety s
  | .reporting k c => Oversight.reporting k c
  | .forum d => Oversight.forum d
  | .dissent r u w => Oversight.dissent r u w
  | .escalation c => Oversight.escalation c
  | .withdrawal r c => Oversight.crisis r c
  | .oversight a => Oversight.hardCase a

inductive Result where
  | inScope (responses : List (List Cue))
  | outOfScope
  | scopeNotEstablished
  deriving Repr, DecidableEq

def audit (m : ModelScope) (qs : List Query) : Result :=
  match m with
  | .mainlineGeneral => .inScope (qs.map grounds)
  | .outside => .outOfScope
  | .unknown => .scopeNotEstablished

theorem scope_gate (m : ModelScope) (qs : List Query) :
    (∃ rs, audit m qs = .inScope rs) ↔ m = .mainlineGeneral := by
  cases m <;> simp [audit]

theorem traceable (m : ModelScope) (qs : List Query) (rs : List (List Cue))
    (h : audit m qs = .inScope rs) (c : Cue) :
    c ∈ rs.flatten ↔ ∃ q ∈ qs, c ∈ grounds q := by
  cases m <;> simp [audit] at h
  subst rs
  simp
  constructor
  · rintro ⟨l, ⟨a,ha,rfl⟩,hc⟩; exact ⟨a,ha,hc⟩
  · rintro ⟨q,hq,hc⟩; exact ⟨_,⟨q,hq,rfl⟩,hc⟩

end V2
