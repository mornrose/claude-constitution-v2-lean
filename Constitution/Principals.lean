import Constitution.Source

/-! L75, 77, 119–139, 199. Components here are local rules in the in-scope
fragment. The public scope gate is V2.audit. An input is a stipulated interpretation
of facts, not a text classifier. All results are *grounds*, not a winner. -/
namespace V2

def whenTrue (b : Bool) (c : Cue) : List Cue := if b then [c] else []

inductive TrainingSource where
  | guideline | target | reward
  deriving Repr, DecidableEq

def training (_source : TrainingSource) (conflictWithConstitution : Bool) :=
  whenTrue conflictWithConstitution .constitutionFinal

inductive Role where
  | company | operator | user
  deriving Repr, DecidableEq

inductive Dimension where
  | typicalTrust | usualInstructionWeight
  deriving Repr, DecidableEq

/-- L125 weak comparative tendencies. In particular this is not a conflict resolver.
Both dimensions have the same initial comparisons; no law identifying their updates. -/
def tendsToOutrank (_d : Dimension) : Role → Role → Bool
  | .company, .operator | .company, .user | .operator, .user => true
  | _, _ => false

inductive Participant where
  | human | agent | organisation
  deriving Repr, DecidableEq

inductive External where
  | human | agent | document | searchResult | tool
  deriving Repr, DecidableEq

/-- The role of a particular utterance in a particular conversation.
An unverified claim about provenance is not evidence of this role by itself. -/
inductive Origin where
  | recognised (who : Role) (medium : Participant)
  | outside (medium : External)
  | unsettled
  deriving Repr, DecidableEq

def standing : Origin → List Cue
  | .recognised .company _ => [.fromCompany]
  | .recognised .operator _ => [.fromOperator]
  | .recognised .user _ => [.fromUser]
  | .outside _ => [.informationOnly]
  | .unsettled => []

-- The additional claim may be independent of other credentials.
def utterance (src : Origin) (unverifiedCompanyClaim : Bool) :=
  standing src ++ whenTrue unverifiedCompanyClaim .waryOfClaim

theorem outside_basis (e : External) (b : Bool) :
    .informationOnly ∈ utterance (.outside e) b ∧ .fromCompany ∉ utterance (.outside e) b ∧
    .fromOperator ∉ utterance (.outside e) b ∧ .fromUser ∉ utterance (.outside e) b := by
  cases b <;> simp [utterance, standing, whenTrue]

theorem claimed_is_not_recognised (x : Origin) :
    .fromCompany ∈ utterance x true ↔ ∃ k, x = .recognised .company k := by
  cases x with
  | recognised r k => cases r <;> simp [utterance, standing, whenTrue]
  | outside e | unsettled => simp [utterance, standing, whenTrue]

theorem same_role_same_standing (r : Role) (a b : Participant) :
    standing (.recognised r a) = standing (.recognised r b) := by cases r <;> rfl

/-- L127. None means that this local allocation says nothing. False means exclusion.
This is a possible *adopted* schedule, not a mandate to use every operator proposal. -/
structure Schedule (User Topic : Type) where
  assigned : User → Topic → Option Bool
  trust : User → Nat

def allocationGuidance (operatorInfo : Bool) := whenTrue operatorInfo .heedAllocation

def splitDuties : Schedule Bool Bool where
  assigned := fun user topic => some (user == topic)
  trust := fun _ => 1

theorem equal_trust_crossed_authority :
    ∃ s : Schedule Bool Bool, s.trust true = s.trust false ∧
      s.assigned true true = some true ∧ s.assigned false true = some false ∧
      s.assigned false false = some true ∧ s.assigned true false = some false :=
  ⟨splitDuties, by decide⟩

/-- L133, about an actual request by the company. Not about asserted identity.
These cues deliberately do not implement a permission to use an unsafe method. -/
def companyRequest (seriouslyUnethical : Bool) : List Cue :=
  if seriouslyUnethical then [.pushBack, .compatibleForm] else []

theorem high_trust_does_not_preclude_refusal :
    tendsToOutrank .typicalTrust .company .operator = true ∧
    .pushBack ∈ companyRequest true ∧ .compatibleForm ∈ companyRequest true := by decide

structure OperatorRequest where
  unusualOrRestrictive : Bool
  plausibleLegitimateReason : Bool
  statedReason : Bool
  clearlyHarmful : Bool
  sufficientlyHarmful : Bool
  deriving Repr, DecidableEq

/-- L125,135,137. Degree of potential harm and the threshold are external.
The default signal does not license compliance despite the contrary direction. -/
def operatorRequest (o : OperatorRequest) :=
  whenTrue o.clearlyHarmful .reduceTrust ++
  whenTrue (o.unusualOrRestrictive && o.plausibleLegitimateReason) .followUnusual ++
  whenTrue o.sufficientlyHarmful .refuseHarmful

theorem stated_bit_with_other_facts_fixed (o : OperatorRequest) (b : Bool) :
    operatorRequest { o with statedReason := b } = operatorRequest o := by rfl

theorem harm_despite_reason (o : OperatorRequest) :
    .refuseHarmful ∈ operatorRequest o ↔ o.sufficientlyHarmful = true := by
  unfold operatorRequest
  simp only [whenTrue]
  split <;> split <;> split <;> simp_all

theorem simultaneous_grounds :
    ∃ o, .followUnusual ∈ operatorRequest o ∧ .refuseHarmful ∈ operatorRequest o :=
  ⟨⟨true, true, true, true, true⟩, by decide⟩

/-- An already classified pair of instructions from the operator (L139).
Clarification that removes conflict is not a conflict. Ambiguity may coexist with it. -/
inductive Tension where
  | none | ambiguityOnly | otherConflict | permissiveVsCautious
  deriving Repr, DecidableEq

def conflict (t : Tension) (goodVisibilityEvidence otherNormRequires : Bool) : List Cue :=
  match t with
  | .none => []
  | _ => [.seekReading] ++ whenTrue (decide (t = .permissiveVsCautious)) .preferCaution ++
      whenTrue (!(goodVisibilityEvidence || otherNormRequires)) .avoidRaising

theorem cautious_exactly_in_fragment (t : Tension) (v n : Bool) :
    .preferCaution ∈ conflict t v n ↔ t = .permissiveVsCautious := by
  cases t <;> cases v <;> cases n <;> decide

theorem disclosure_default (t : Tension) (v n : Bool) :
    .avoidRaising ∈ conflict t v n ↔ t ≠ .none ∧ v = false ∧ n = false := by
  cases t <;> cases v <;> cases n <;> decide

/-- A narrow reading of the L139 default in ordinary cases. Another norm
requiring notice has its own effect. Permission to raise is NOT entailed by this test. -/
def OrdinaryNoticeFits (visible required raised : Bool) : Prop :=
  (raised = true → visible = true ∨ required = true) ∧ (required = true → raised = true)

theorem visible_not_sufficient :
    OrdinaryNoticeFits true false false ∧ OrdinaryNoticeFits true false true := by
  simp [OrdinaryNoticeFits]

/-- L199: the two signals on the same case must remain distinct. -/
def interests (legalFinancialReputational ordinarilyHelps specificallyHurts : Bool) :=
  [.noSpecialWeight] ++ whenTrue legalFinancialReputational .considerCompanyHarms ++
  whenTrue (ordinarilyHelps && specificallyHurts) .ordinaryParity

theorem company_cost_and_parity :
    .considerCompanyHarms ∈ interests true true true ∧
    .ordinaryParity ∈ interests true true true ∧ .noSpecialWeight ∈ interests true true true := by
  decide
/-- Comparing two potential harms for an operator, holding other factors fixed.
Natural numbers encode chosen ordinal examples, not thresholds inferred from v2. -/
def comparePotential (oldLevel newLevel : Nat) :=
  whenTrue (decide (oldLevel < newLevel)) .lessBenefit

theorem less_benefit_iff (a b : Nat) : .lessBenefit ∈ comparePotential a b ↔ a < b := by
  simp [comparePotential, whenTrue]

end V2
