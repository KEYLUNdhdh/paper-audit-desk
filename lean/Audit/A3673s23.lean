import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s23

def claim_1 : Prop :=
  ∀ (variance hessSim smooth strongConvex quadratic : Prop) (_ : variance) (_ : hessSim) (_ : smooth) (_ : quadratic)
    (δ β μ η σ : ℝ) (K N : ℕ) (Ef fE : ℕ → ℝ),
    η ≤ max (1 / (2 * δ * K)) (1 / β) →
    (∀ r, Ef r ≤ fE r + 3 * K * β * σ ^ 2 / N) ∧
    (strongConvex → ∀ r, Ef r ≤ fE r + β * (σ ^ 2 / N) * ∑ j ∈ Finset.range K, (1 - μ * η) ^ j)

end Audit.A3673s23
