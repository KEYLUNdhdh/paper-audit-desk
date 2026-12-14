import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s13

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (dpm : ℝ)
      (normΛ : F → ℝ) (A : ℕ),
      Nat.Prime (Fintype.card F) →
      (n : ℝ) ^ ((n : ℝ) / 2) < (Fintype.card F : ℝ) →
      (∀ x, 0 ≤ normΛ x ∧ normΛ x ≤ 1) →
      (∀ x y, normΛ (x + y) ≤ normΛ x + normΛ y) →
      A = (Finset.univ.filter (fun x => normΛ x ≤ 1 / 100)).card →
      C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - dpm) ≤ |(A : ℝ)| ∧
      |(A : ℝ)| ≤ |((A + A : ℕ) : ℝ)| ∧
      |((A + A : ℕ) : ℝ)| ≤ C * (2 : ℝ) ^ ((n : ℝ) - dpm)

end Audit.A3562s13
