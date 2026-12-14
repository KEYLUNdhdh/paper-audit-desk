import Mathlib
import Audit.A3757
import Audit.A3757s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3757s1

theorem solution : Audit.A3757.claim_1 ↔ Audit.A3757s1.claim_1 := by
  unfold Audit.A3757.claim_1 Audit.A3757s1.claim_1 Audit.A3757.logK2 Audit.A3757.compK
  constructor
  · intro h lam hlam x hx
    have e := h lam x hlam hx
    have hi : deriv^[2] (fun t : ℝ => Real.log ((t * lam + 1) ^ ((t - 1) / t))) =
        deriv (deriv (fun t : ℝ => Real.log ((t * lam + 1) ^ ((t - 1) / t)))) := by
      funext y
      simp [Function.iterate_succ_apply]
    rw [hi] at e
    exact e
  · intro h p x hp hx
    have e := h p hp x hx
    have hi : deriv^[2] (fun t : ℝ => Real.log ((t * p + 1) ^ ((t - 1) / t))) =
        deriv (deriv (fun t : ℝ => Real.log ((t * p + 1) ^ ((t - 1) / t)))) := by
      funext y
      simp [Function.iterate_succ_apply]
    rw [hi]
    exact e

end Sub.S3757s1
