import Mathlib
import Audit.A2599
import Audit.A2599s13

set_option autoImplicit false

namespace Sub.S2599s13

theorem solution : Audit.A2599.claim_13 ↔ Audit.A2599s13.claim_1 := by
  constructor
  · intro h13
    unfold Audit.A2599s13.claim_1
    refine ⟨?_, ?_⟩
    · intro K _ w hw a A x y hx hy hcond
      have hcondEq : ∀ i, w i * RCLike.re ((A * y i - x i) * (star (x i) - star a * star (y i))) = w i * Audit.A2599.auditCond a A x y i := by
        intro i
        have hstar : star (x i) - star a * star (y i) = starRingEnd K (x i - a * y i) := by
          simp only [map_sub, map_mul, starRingEnd_apply, star_sub, star_mul] <;> ring
        rw [hstar]
        simp only [Audit.A2599.auditCond]
      have hcrossEq : ∀ i, algebraMap ℝ K (w i) * x i * star (y i) = w i • Audit.A2599.auditCross x y i := by
        intro i
        simp only [Audit.A2599.auditCross, Algebra.smul_def, starRingEnd_apply] <;> ring
      have hx' : Summable (fun i => ((⟨w i, hw i⟩ : NNReal) : ℝ) * Audit.A2599.auditNormSq x i) := by
        have heq : (fun i => ((⟨w i, hw i⟩ : NNReal) : ℝ) * Audit.A2599.auditNormSq x i) = (fun i => w i * ‖x i‖ ^ 2) := by
          funext i
          simp [Audit.A2599.auditNormSq]
        rw [heq]
        exact hx
      have hy' : Summable (fun i => ((⟨w i, hw i⟩ : NNReal) : ℝ) * Audit.A2599.auditNormSq y i) := by
        have heq : (fun i => ((⟨w i, hw i⟩ : NNReal) : ℝ) * Audit.A2599.auditNormSq y i) = (fun i => w i * ‖y i‖ ^ 2) := by
          funext i
          simp [Audit.A2599.auditNormSq]
        rw [heq]
        exact hy
      have hcond' : 0 ≤ ∑' i, ((⟨w i, hw i⟩ : NNReal) : ℝ) * Audit.A2599.auditCond a A x y i := by
        have heq : (∑' i, ((⟨w i, hw i⟩ : NNReal) : ℝ) * Audit.A2599.auditCond a A x y i) = ∑' i, w i * RCLike.re ((A * y i - x i) * (star (x i) - star a * star (y i))) := by
          apply tsum_congr
          intro i
          exact (hcondEq i).symm
        rw [heq]
        exact hcond
      have hb := h13.1 K (fun i => (⟨w i, hw i⟩ : NNReal)) a A x y hx' hy' hcond'
      have hX : (∑' i, ((⟨w i, hw i⟩ : NNReal) : ℝ) * Audit.A2599.auditNormSq x i) = ∑' i, w i * ‖x i‖ ^ 2 := by
        apply tsum_congr
        intro i
        simp [Audit.A2599.auditNormSq]
      have hY : (∑' i, ((⟨w i, hw i⟩ : NNReal) : ℝ) * Audit.A2599.auditNormSq y i) = ∑' i, w i * ‖y i‖ ^ 2 := by
        apply tsum_congr
        intro i
        simp [Audit.A2599.auditNormSq]
      have hZ : (∑' i, ((⟨w i, hw i⟩ : NNReal) : ℝ) • Audit.A2599.auditCross x y i) = ∑' i, algebraMap ℝ K (w i) * x i * star (y i) := by
        apply tsum_congr
        intro i
        exact (hcrossEq i).symm
      refine ⟨?_, ?_⟩
      · have hb1 := hb.1
        rw [← hX, ← hY, ← hZ]
        exact hb1
      · have hb2 := hb.2
        rw [← hX, ← hY, ← hZ]
        exact hb2
    · intro C hC
      apply h13.2 C
      intro K _ w a A f g hf hg hcond
      have hcondEq : ∀ i, (w i : ℝ) * RCLike.re ((A * g i - f i) * (star (f i) - star a * star (g i))) = (w i : ℝ) * Audit.A2599.auditCond a A f g i := by
        intro i
        have hstar : star (f i) - star a * star (g i) = starRingEnd K (f i - a * g i) := by
          simp only [map_sub, map_mul, starRingEnd_apply, star_sub, star_mul] <;> ring
        rw [hstar]
        simp only [Audit.A2599.auditCond]
      have hcrossEq : ∀ i, algebraMap ℝ K (w i : ℝ) * f i * star (g i) = (w i : ℝ) • Audit.A2599.auditCross f g i := by
        intro i
        simp only [Audit.A2599.auditCross, Algebra.smul_def, starRingEnd_apply] <;> ring
      have hf' : Summable (fun i => (w i : ℝ) * ‖f i‖ ^ 2) := by
        have heq : (fun i => (w i : ℝ) * ‖f i‖ ^ 2) = (fun i => (w i : ℝ) * Audit.A2599.auditNormSq f i) := by
          funext i
          simp [Audit.A2599.auditNormSq]
        rw [heq]
        exact hf
      have hg' : Summable (fun i => (w i : ℝ) * ‖g i‖ ^ 2) := by
        have heq : (fun i => (w i : ℝ) * ‖g i‖ ^ 2) = (fun i => (w i : ℝ) * Audit.A2599.auditNormSq g i) := by
          funext i
          simp [Audit.A2599.auditNormSq]
        rw [heq]
        exact hg
      have hcond' : 0 ≤ ∑' i, (w i : ℝ) * RCLike.re ((A * g i - f i) * (star (f i) - star a * star (g i))) := by
        have heq : (∑' i, (w i : ℝ) * RCLike.re ((A * g i - f i) * (star (f i) - star a * star (g i)))) = ∑' i, (w i : ℝ) * Audit.A2599.auditCond a A f g i := by
          apply tsum_congr
          intro i
          exact hcondEq i
        rw [heq]
        exact hcond
      have hb := hC K (fun i => (w i : ℝ)) (fun i => (w i).coe_nonneg) a A f g hf' hg' hcond'
      have hX : (∑' i, (w i : ℝ) * Audit.A2599.auditNormSq f i) = ∑' i, (w i : ℝ) * ‖f i‖ ^ 2 := by
        apply tsum_congr
        intro i
        simp [Audit.A2599.auditNormSq]
      have hY : (∑' i, (w i : ℝ) * Audit.A2599.auditNormSq g i) = ∑' i, (w i : ℝ) * ‖g i‖ ^ 2 := by
        apply tsum_congr
        intro i
        simp [Audit.A2599.auditNormSq]
      have hZ : (∑' i, (w i : ℝ) • Audit.A2599.auditCross f g i) = ∑' i, algebraMap ℝ K (w i : ℝ) * f i * star (g i) := by
        apply tsum_congr
        intro i
        exact (hcrossEq i).symm
      unfold Audit.A2599.auditNumericBounds
      refine ⟨?_, ?_⟩
      · exact (h13.1 K w a A f g hf hg hcond).1
      · rw [hX, hY, hZ]
        exact hb
  · intro _
    exact Audit.A2599.prove_claim_13

end Sub.S2599s13
