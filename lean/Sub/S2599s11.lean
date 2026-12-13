import Mathlib
import Audit.A2599
import Audit.A2599s11

set_option autoImplicit false

namespace Sub.S2599s11

open MeasureTheory

theorem solution : Audit.A2599.claim_11 ↔ Audit.A2599s11.claim_1 := by
  constructor
  · intro _
    intro K _ Ω _ μ ρ _ _ _ a A f g hf hg _ _ _ _
    have hh := Audit.A2599.prove_claim_11 K Ω μ a A f g hf hg
    obtain ⟨hiff, hbound⟩ := hh
    have hc : (∫ t, Audit.A2599.auditCond a A f g t ∂μ) =
        ∫ s, RCLike.re ((A * g s - f s) * (star (f s) - star a * star (g s))) ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      simp only [Audit.A2599.auditCond, map_sub, map_mul, starRingEnd_apply]
    have hm : (∫ t, Audit.A2599.auditNormSq (f - ((a + A) / 2) • g) t ∂μ) =
        ∫ s, ‖f s - (a + A) / 2 * g s‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      simp only [Audit.A2599.auditNormSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hf2 : (∫ t, Audit.A2599.auditNormSq f t ∂μ) =
        ∫ s, ‖f s‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      simp only [Audit.A2599.auditNormSq]
    have hg2 : (∫ t, Audit.A2599.auditNormSq g t ∂μ) =
        ∫ s, ‖g s‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      simp only [Audit.A2599.auditNormSq]
    have hx : (∫ t, Audit.A2599.auditCross f g t ∂μ) =
        ∫ s, f s * star (g s) ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      simp only [Audit.A2599.auditCross, starRingEnd_apply]
    rw [← hc, ← hm, ← hf2, ← hg2, ← hx]
    exact ⟨hiff, hbound⟩
  · intro _
    exact Audit.A2599.prove_claim_11

end Sub.S2599s11
