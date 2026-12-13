import Mathlib

set_option autoImplicit false

namespace Audit.A3069s11

open MeasureTheory Filter Topology
def claim_1 : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A]
    (μn : ℕ → A → ℝ) (μ : A → ℝ),
    (∀ n a, 0 ≤ μn n a) → (∀ n, ∑ a, μn n a = 1) →
    (∀ a, 0 ≤ μ a) → (∑ a, μ a = 1) →
    (∀ a, Tendsto (fun n => μn n a) atTop (𝓝 (μ a))) →
    ∃ πn : ℕ → A × A → ℝ,
      (∀ n p, 0 ≤ πn n p) → (∀ n, ∑ p, πn n p = 1) →
      (∀ n a, ∑ b, πn n (a, b) = μn n a) →
      (∀ n b, ∑ a, πn n (a, b) = μ b) →
      (∀ a b, Tendsto (fun n => πn n (a, b)) atTop (𝓝 (if a = b then μ a else 0)))

end Audit.A3069s11
