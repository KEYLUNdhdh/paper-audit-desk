import Mathlib
import Audit.A3306
import Audit.A3306s64

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s64

theorem solution : Audit.A3306.claim_64 ↔ Audit.A3306s64.claim_1 := by
  have hp : ∀ (z : ℂ) (n : ℕ), Audit.A3306s64.complexPow z n = z ^ n := by
    intro z n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Audit.A3306s64.complexPow]
      rw [ih, pow_succ, mul_comm]
  constructor
  · intro h a ha w hw
    have h2 := h a ha w hw
    simp only [hp]
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact h2
  · intro h a ha w hw
    have h2 := h a ha w hw
    simp only [hp] at h2
    rw [zpow_neg, zpow_natCast, ← one_div] at h2
    exact h2

end Sub.S3306s64
