import Mathlib
import Audit.A3306
import Audit.A3306s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s36

theorem solution : Audit.A3306.claim_36 ↔ Audit.A3306s36.claim_1 := by
  have h₁ : ¬ Audit.A3306.claim_36 := by
    intro h
    have h2 := (h 0).1
    simp only [Audit.A3306.stepsL] at h2
    norm_num [Finset.sum_range_succ] at h2
  have h₂ : ¬ Audit.A3306s36.claim_1 := by
    intro h
    have h2 := (h 1).1 (by norm_num)
    norm_num [Finset.sum_range_succ] at h2
  exact ⟨fun h => absurd h h₁, fun h => absurd h h₂⟩

end Sub.S3306s36
