import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s5

def SourceDistribution : Prop :=
  True

def BayesOptimalRegressor : Prop :=
  True

def EqualizedOdds : Prop :=
  True

def EqualOpportunity : Prop :=
  True

def DerivedFrom : Prop :=
  True

def LossObjective : Prop :=
  True

def claim_1 : Prop :=
  ∀ (Ω : Type) (X A : Type) (Y : Type)
    (joint : Ω → X → A → Y → ℝ)
    (hjoint : SourceDistribution)
    (Xval : Ω → X)
    (Aval : Ω → A)
    (Yval : Ω → Y)
    (loss : Bool → Bool → ℝ)
    (R : Ω → ℝ)
    (hR : BayesOptimalRegressor)
    (equalizedOdds : (Ω → Bool) → Prop)
    (equalOpportunity : (Ω → Bool) → Prop)
    (derivedFrom : (Ω → Bool) → Prop)
    (lossObjective : (Ω → Bool) → ℝ),
    ∃ (Ystar : Ω → Bool) (Yopp : Ω → Bool),
      equalizedOdds Ystar ∧
      equalOpportunity Yopp ∧
      derivedFrom Ystar ∧
      derivedFrom Yopp ∧
      (∀ pred : Ω → Bool,
        equalizedOdds pred →
          lossObjective Ystar ≤ lossObjective pred) ∧
      (∀ pred : Ω → Bool,
        equalOpportunity pred →
          lossObjective Yopp ≤ lossObjective pred)

end Audit.A3504s5
