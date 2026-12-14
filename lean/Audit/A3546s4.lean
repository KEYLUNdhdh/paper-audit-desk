import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s4

def claim_1 : Prop :=
  ∀ (ℓ N : ℕ), 1 ≤ ℓ → ℓ ≤ N →
  ∀ (ξ ξ' b b' η η' ζ : ℕ → ℝ),
    (∀ (k : ℕ), ℓ ≤ k → k ≤ N → 0 < ξ k) →
    (∀ (k : ℕ), ℓ ≤ k → k ≤ N → 0 < ξ' k) →
    (∀ (k : ℕ), ℓ ≤ k → k ≤ N → 0 < b k) →
    (∀ (k : ℕ), ℓ < k → k ≤ N → η k = ξ k / ξ (k - 1)) →
    (∀ (k : ℕ), ℓ < k → k ≤ N → η' k = ξ' k / ξ' (k - 1)) →
    (∀ (k : ℕ), ℓ ≤ k → k ≤ N → ζ k = ξ' k / ξ k) →
    ζ ℓ = b ℓ ∧
    ∀ (k : ℕ), ℓ < k → k ≤ N →
      η' k = b k * (1 + η k / ζ (k - 1)) ∧
      ζ k = b k * (1 + ζ (k - 1) / η k) ∧
      b' k = ((ζ (k - 1))⁻¹ + (η k)⁻¹)⁻¹

end Audit.A3546s4
