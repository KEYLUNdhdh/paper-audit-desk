import Mathlib
import Audit.A2599
import Audit.A2599s15

set_option autoImplicit false

namespace Sub.S2599s15

theorem solution : Audit.A2599.claim_15 ↔ Audit.A2599s15.claim_1 := by
  constructor
  · intro h K _ a A x y hx hy hcond
    have heq : (∑' i, Audit.A2599.auditCond a A x y i) =
        ∑' i, RCLike.re ((A * y i - x i) * (star (x i) - star a * star (y i))) := by
      apply tsum_congr
      intro i
      simp only [Audit.A2599.auditCond, map_sub, map_mul, starRingEnd_apply]
    have hcond' : 0 ≤ ∑' i, Audit.A2599.auditCond a A x y i := by
      rw [heq]
      exact hcond
    have hres := h K a A x y hx hy hcond'
    have hcross : (∑' i, Audit.A2599.auditCross x y i) = ∑' i, x i * star (y i) := by
      apply tsum_congr
      intro i
      simp only [Audit.A2599.auditCross, starRingEnd_apply]
    unfold Audit.A2599.auditNumericBounds at hres
    rw [hcross] at hres
    exact hres
  · intro h K _ a A x y hx hy hcond
    have heq : (∑' i, Audit.A2599.auditCond a A x y i) =
        ∑' i, RCLike.re ((A * y i - x i) * (star (x i) - star a * star (y i))) := by
      apply tsum_congr
      intro i
      simp only [Audit.A2599.auditCond, map_sub, map_mul, starRingEnd_apply]
    have hcond' : 0 ≤ ∑' i, RCLike.re ((A * y i - x i) * (star (x i) - star a * star (y i))) := by
      rw [← heq]
      exact hcond
    have hres := h K a A x y hx hy hcond'
    have hcross : (∑' i, Audit.A2599.auditCross x y i) = ∑' i, x i * star (y i) := by
      apply tsum_congr
      intro i
      simp only [Audit.A2599.auditCross, starRingEnd_apply]
    unfold Audit.A2599.auditNumericBounds
    rw [hcross]
    exact hres

end Sub.S2599s15
