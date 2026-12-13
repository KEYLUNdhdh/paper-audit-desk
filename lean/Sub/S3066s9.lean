import Mathlib
import Audit.A3066
import Audit.A3066s9

set_option autoImplicit false

namespace Sub.S3066s9

theorem solution : Audit.A3066.claim_9 ↔ Audit.A3066s9.claim_1 := by
  constructor
  · intro _
    intro h2 hInterpolated mu alpha _ _
    simp [Audit.A3066s9.CalibrationGap]
  · intro _
    intro h k a hmix
    obtain ⟨ha0, ha1, hu, hm⟩ := hmix
    obtain ⟨f, hf, heq⟩ := k.attain
    have hv : ∀ p : Audit.A3066.Score, |Audit.A3066.valS p| ≤ 1 := by
      intro p
      unfold Audit.A3066.valS
      rw [abs_of_nonneg p.2.1]
      exact p.2.2
    have hg : Audit.A3066.testS (fun p => Audit.A3066.valS p * f p) := by
      constructor
      · exact measurable_subtype_coe.mul hf.1
      · intro p
        rw [abs_mul]
        calc |Audit.A3066.valS p| * |f p| ≤ 1 * 1 :=
              mul_le_mul (hv p) (hf.2 p) (abs_nonneg _) zero_le_one
          _ = 1 := by norm_num
    have hm_y := (hm f hf).2
    have hm_m := (hm (fun p => Audit.A3066.valS p * f p) hg).1
    have hdiff :
        (∫ p, f p ∂k.y) - (∫ p, Audit.A3066.valS p * f p ∂k.m) =
          (1 - a) * ((∫ p, f p ∂h.y) - (∫ p, Audit.A3066.valS p * f p ∂h.m)) := by
      rw [hm_y, hm_m]
      simp only [Audit.A3066.valS]
      ring
    rw [← heq, hdiff]
    exact mul_le_mul_of_nonneg_left (h.upper f hf) (sub_nonneg.mpr ha1)

end Sub.S3066s9
