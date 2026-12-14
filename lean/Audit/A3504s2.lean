import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s2

def Gamma (conditional : Bool → Bool → Bool → ℝ) (predictor : Bool) (a : Bool) : ℝ × ℝ :=
  (conditional false a predictor, conditional true a predictor)

def P (gamma : Bool → Bool → ℝ × ℝ) (a : Bool) (predictor : Bool) : Set (ℝ × ℝ) :=
  {p | ∃ l0 l1 l2 l3 : ℝ,
    0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧
    l0 + l1 + l2 + l3 = 1 ∧
    p.1 = l0 * (0, 0).1 + l1 * (gamma a predictor).1 +
      l2 * (gamma a (not predictor)).1 + l3 * (1, 1).1 ∧
    p.2 = l0 * (0, 0).2 + l1 * (gamma a predictor).2 +
      l2 * (gamma a (not predictor)).2 + l3 * (1, 1).2}

def claim_1 : Prop :=
  ∀ (gamma : Bool → Bool → ℝ × ℝ) (derived : Bool → Bool → Prop)
    (predictor tilde : Bool),
    derived predictor tilde ↔
      ∀ a : Bool, gamma a tilde ∈ P gamma a predictor

end Audit.A3504s2
