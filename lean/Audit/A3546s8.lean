import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s8

def IsW0 (N : ℕ) (t : ℕ → ℕ → ℝ) : Prop :=
  (∀ k ℓ : ℕ, ℓ = 0 → t k ℓ = 0) ∧
  (∀ k ℓ : ℕ, ℓ > k → t k ℓ = 0) ∧
  (∀ k ℓ : ℕ, k > N → t k ℓ = 0)

def StrictConcaveOnW0 (N : ℕ) (F : (ℕ → ℕ → ℝ) → ℝ) : Prop :=
  ∀ x y : ℕ → ℕ → ℝ, IsW0 N x → IsW0 N y → x ≠ y →
    ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a * F x + b * F y <
        F (fun k ℓ => a * x k ℓ + b * y k ℓ)

def claim_1 : Prop :=
  ∀ (N : ℕ) (F : (ℕ → ℕ → ℝ) → ℝ), 1 ≤ N →
    StrictConcaveOnW0 N F →
      ∃! t0 : ℕ → ℕ → ℝ,
        IsW0 N t0 ∧
        (∀ t : ℕ → ℕ → ℝ, IsW0 N t → F t ≤ F t0) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ N →
          ∑ ℓ ∈ Finset.Icc 1 k, t0 k ℓ = 0)

end Audit.A3546s8
