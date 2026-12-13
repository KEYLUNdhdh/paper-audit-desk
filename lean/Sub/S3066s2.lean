import Mathlib
import Audit.A3066
import Audit.A3066s2

set_option autoImplicit false

namespace Sub.S3066s2

theorem solution : Audit.A3066.claim_2 ↔ Audit.A3066s2.claim_1 := by
  constructor
  · intro _ h δ μ hle
    have h0 : (0 : ℝ) ≤ δ := hle
    have hz : μ * Audit.A3066s2.cfn h - (1 - μ) * Audit.A3066s2.cfp h = 0 := by
      simp [Audit.A3066s2.cfn, Audit.A3066s2.cfp]
    rw [hz]
    simp
    linarith
  · intro _ h d hd
    have hf1 : Audit.A3066.testS (fun _ => (1 : ℝ)) :=
      ⟨measurable_const, fun _ => by norm_num⟩
    have hfm1 : Audit.A3066.testS (fun _ => (-1 : ℝ)) :=
      ⟨measurable_const, fun _ => by norm_num⟩
    have hupper1 := h.upper _ hf1
    have hupper2 := h.upper _ hfm1
    simp only [mul_one] at hupper1
    simp only [mul_neg, mul_one, MeasureTheory.integral_neg] at hupper2
    rw [h.base] at hupper1 hupper2
    have habs : |h.u - ∫ p, Audit.A3066.valS p ∂h.m| ≤ h.gap := by
      rw [abs_le]
      constructor <;> linarith
    have hu0 : h.u ≠ 0 := ne_of_gt h.pos
    have h1u : (1 - h.u) ≠ 0 := by
      have : h.u < 1 := h.lt
      linarith
    have hexp : h.u * Audit.A3066.fnr h - (1 - h.u) * Audit.A3066.fp h =
        h.u - ∫ p, Audit.A3066.valS p ∂h.m := by
      unfold Audit.A3066.fnr Audit.A3066.fp Audit.A3066.avg Audit.A3066.hit
      field_simp
      ring
    rw [hexp]
    have hnonneg : (0 : ℝ) ≤ h.gap :=
      le_trans (abs_nonneg _) habs
    linarith

end Sub.S3066s2
