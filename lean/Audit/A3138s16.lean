import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s16

def claim_1 : Prop :=
  ∀ K : ℝ, 1 ≤ K →
  (∃ C : ℝ, 0 < C ∧ ∀ S : Set ℕ, (∀ p ∈ S, Nat.Prime p) →
    Real.exp (K * ∑' p : S, ((p : ℕ) : ℝ)⁻¹) ≤
      1 + C * ∑' p : S, (Real.log ((p : ℕ) : ℝ)) ^ K / ((p : ℕ) : ℝ)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ S : Set ℕ, (∀ p ∈ S, Nat.Prime p) →
    max (Real.exp (K * ∑' p : S, ((p : ℕ) : ℝ)⁻¹) - 1) 0 ≤
      C * ∑' p : S, (Real.log ((p : ℕ) : ℝ)) ^ K / ((p : ℕ) : ℝ))

end Audit.A3138s16
