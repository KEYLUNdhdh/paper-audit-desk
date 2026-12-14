import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s12

structure Distribution (D : Type) where
  expectedValue : (D → ℝ) → ℝ
  iidSamples : List D → Prop

structure LocalAverageAlgorithm (D : Type) where
  output : List D → ℝ
  noiseSum : List D → ℝ
  noiseIsLaplace : List D → Prop
  approximationProbability : (D → ℝ) → ℝ → ℝ → ℝ → List D → ℝ

def IidSamples (D : Type) (μ : Distribution D) (z : List D) : Prop :=
  μ.iidSamples z

def IsLocalLaplaceAverage (D : Type) (A : LocalAverageAlgorithm D)
    (g : D → ℝ) (b ε : ℝ) : Prop :=
  ∀ z,
    A.output z =
        (z.map g).sum / (z.length : ℝ) + A.noiseSum z ∧
      A.noiseIsLaplace z

def claim_1 : Prop :=
  ∀ (D : Type) (μ : Distribution D) (A_g : LocalAverageAlgorithm D)
    (g : D → ℝ) (b ε τ β : ℝ),
    0 ≤ b ∧ 0 < ε ∧ 0 < τ ∧ τ < 1 ∧ 0 < β ∧ β < 1 ∧
    (∀ x : D, -b ≤ g x ∧ g x ≤ b) ∧
    IsLocalLaplaceAverage D A_g g b ε →
      ∃ c : ℝ, c > 0 ∧
        ∀ z : List D,
          0 < z.length ∧
          IidSamples D μ z ∧
          (z.length : ℝ) ≥ c * (Real.log (1 / β) * b ^ 2 / (ε ^ 2 * τ ^ 2)) →
            A_g.approximationProbability g b ε τ z ≥ 1 - β

end Audit.A3766s12
