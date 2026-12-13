import Mathlib
import Audit.A2599
import Audit.A2599s14

set_option autoImplicit false

namespace Sub.S2599s14

theorem solution : Audit.A2599.claim_14 ↔ Audit.A2599s14.claim_1 := by
  constructor
  · intro h K _ w a A x y hw hx hy hcond
    have heq : ∀ i, Audit.A2599.auditCond a A x y i =
        RCLike.re ((A * y i - x i) * (star (x i) - star a * star (y i))) := by
      intro i
      simp [Audit.A2599.auditCond]
    have hx' : Summable (fun i => ((⟨w i, hw i⟩ : NNReal) : ℝ) *
        Audit.A2599.auditNormSq x i) := hx
    have hy' : Summable (fun i => ((⟨w i, hw i⟩ : NNReal) : ℝ) *
        Audit.A2599.auditNormSq y i) := hy
    have hcond' : ∀ i, 0 ≤ Audit.A2599.auditCond a A x y i := by
      intro i
      rw [heq i]
      exact hcond i
    have key := h K (fun i => (⟨w i, hw i⟩ : NNReal)) a A x y hx' hy' hcond'
    have hfun : (fun i => w i * RCLike.re ((A * y i - x i) *
        (star (x i) - star a * star (y i)))) =
        (fun i => ((⟨w i, hw i⟩ : NNReal) : ℝ) * Audit.A2599.auditCond a A x y i) := by
      funext i
      simp only [heq i, NNReal.coe_mk]
    rw [hfun]
    exact key
  · intro h K _ w a A f g hf hg hcond
    have heq : ∀ i, Audit.A2599.auditCond a A f g i =
        RCLike.re ((A * g i - f i) * (star (f i) - star a * star (g i))) := by
      intro i
      simp [Audit.A2599.auditCond]
    have hf' : Summable (fun i => (w i : ℝ) * ‖f i‖ ^ 2) := hf
    have hg' : Summable (fun i => (w i : ℝ) * ‖g i‖ ^ 2) := hg
    have hcond' : ∀ i, 0 ≤ RCLike.re ((A * g i - f i) *
        (star (f i) - star a * star (g i))) := by
      intro i
      rw [← heq i]
      exact hcond i
    have key := h K (fun i => (w i : ℝ)) a A f g (fun i => (w i).coe_nonneg) hf' hg' hcond'
    have hfun : (fun i => (w i : ℝ) * Audit.A2599.auditCond a A f g i) =
        (fun i => (w i : ℝ) * RCLike.re ((A * g i - f i) *
        (star (f i) - star a * star (g i)))) := by
      funext i
      simp only [heq i]
    rw [hfun]
    exact key

end Sub.S2599s14
