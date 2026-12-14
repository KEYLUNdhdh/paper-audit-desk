import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s25

noncomputable def w (μ η : ℝ) (k : ℕ) : ℝ := (1 - μ * η / 6) ^ (1 - (k : ℝ))

noncomputable def claim_1 : Prop :=
  ∀ (K N : ℕ) (β δ μ η σ : ℝ),
    K ≥ 1 → N ≥ 1 →
    β > 0 → δ ≥ 0 → μ ≥ 0 → σ ≥ 0 → η > 0 →
    η ≤ 1 / (10 * β) →
    (δ > 0 → η ≤ 1 / (21 * δ * (K : ℝ))) →
    (μ > 0 → η ≤ 1 / (10 * μ * (K : ℝ))) →
    ∀ (g : ℕ → ℝ) (a b : ℝ),
    (∀ k, 1 ≤ k → k ≤ K → g k ≥ 0) →
    (η / 6) * ∑ k ∈ Finset.Icc 1 K,
        w μ η k * g k ≤
      a - w μ η K * b +
      ∑ k ∈ Finset.Icc 1 K,
        w μ η k * 8 * η * σ ^ 2 / (N : ℝ)

end Audit.A3673s25
