import Mathlib
import Audit.A2599
import Audit.A2599s16

set_option autoImplicit false

namespace Sub.S2599s16

theorem solution : Audit.A2599.claim_16 ↔ Audit.A2599s16.claim_1 := by
  have eNorm : ∀ (u : ℕ → ℝ) (i : ℕ), Audit.A2599.auditNormSq u i = (|u i|) ^ 2 := by
    intro u i
    unfold Audit.A2599.auditNormSq
    rw [Real.norm_eq_abs]
  have eCond : ∀ (a A : ℝ) (u v : ℕ → ℝ) (i : ℕ),
      Audit.A2599.auditCond a A u v i = (A * v i - u i) * (u i - a * v i) := by
    intro a A u v i
    unfold Audit.A2599.auditCond
    simp [RCLike.re_to_real, RCLike.conj_to_real]
  constructor
  · intro h w x y a A hw ha hxy
    have h16 := h a A ha x y hxy
    constructor
    · intro hsx hsy
      have hsx' : Summable (fun i => ((⟨w i, hw i⟩ : NNReal) : ℝ) *
          Audit.A2599.auditNormSq x i) := by
        have he : (fun i => ((⟨w i, hw i⟩ : NNReal) : ℝ) * Audit.A2599.auditNormSq x i) =
            (fun i => w i * (|x i|) ^ 2) := by
          funext i
          simp [eNorm]
        rw [he]
        exact hsx
      have hsy' : Summable (fun i => ((⟨w i, hw i⟩ : NNReal) : ℝ) *
          Audit.A2599.auditNormSq y i) := by
        have he : (fun i => ((⟨w i, hw i⟩ : NNReal) : ℝ) * Audit.A2599.auditNormSq y i) =
            (fun i => w i * (|y i|) ^ 2) := by
          funext i
          simp [eNorm]
        rw [he]
        exact hsy
      have h1 := h16.1 (fun i => (⟨w i, hw i⟩ : NNReal)) hsx' hsy'
      unfold Audit.A2599s16.cond_5_2
      have he : (∑' i : ℕ, w i * ((A * y i - x i) * (x i - a * y i))) =
          ∑' i : ℕ, ((⟨w i, hw i⟩ : NNReal) : ℝ) * Audit.A2599.auditCond a A x y i := by
        apply tsum_congr
        intro i
        simp [eCond]
      rw [he]
      exact h1
    · intro hsx hsy
      have hsx' : Summable (Audit.A2599.auditNormSq x) := by
        have he : Audit.A2599.auditNormSq x = (fun i => (|x i|) ^ 2) := by
          funext i
          exact eNorm x i
        rw [he]
        exact hsx
      have hsy' : Summable (Audit.A2599.auditNormSq y) := by
        have he : Audit.A2599.auditNormSq y = (fun i => (|y i|) ^ 2) := by
          funext i
          exact eNorm y i
        rw [he]
        exact hsy
      have h2 := h16.2 hsx' hsy'
      unfold Audit.A2599s16.cond_5_5
      have he : (∑' i : ℕ, (A * y i - x i) * (x i - a * y i)) =
          ∑' i : ℕ, Audit.A2599.auditCond a A x y i := by
        apply tsum_congr
        intro i
        rw [eCond]
      rw [he]
      exact h2
  · intro h a A ha f g hfg
    constructor
    · intro w hf hg
      have hs := h (fun i => (w i : ℝ)) f g a A (fun i => (w i).coe_nonneg) ha hfg
      have hf' : Summable (fun i => (w i : ℝ) * (|f i|) ^ 2) := by
        have he : (fun i => (w i : ℝ) * (|f i|) ^ 2) =
            (fun i => (w i : ℝ) * Audit.A2599.auditNormSq f i) := by
          funext i
          simp [eNorm]
        rw [he]
        exact hf
      have hg' : Summable (fun i => (w i : ℝ) * (|g i|) ^ 2) := by
        have he : (fun i => (w i : ℝ) * (|g i|) ^ 2) =
            (fun i => (w i : ℝ) * Audit.A2599.auditNormSq g i) := by
          funext i
          simp [eNorm]
        rw [he]
        exact hg
      have hc := hs.1 hf' hg'
      unfold Audit.A2599s16.cond_5_2 at hc
      have he : (∑' i : ℕ, (w i : ℝ) * Audit.A2599.auditCond a A f g i) =
          ∑' i : ℕ, (w i : ℝ) * ((A * g i - f i) * (f i - a * g i)) := by
        apply tsum_congr
        intro i
        rw [eCond]
      rw [he]
      exact hc
    · intro hf hg
      have hs := h (fun _ => (1 : ℝ)) f g a A (fun _ => zero_le_one) ha hfg
      have hf' : Summable (fun i => (|f i|) ^ 2) := by
        have he : (fun i => (|f i|) ^ 2) = Audit.A2599.auditNormSq f := by
          funext i
          exact (eNorm f i).symm
        rw [he]
        exact hf
      have hg' : Summable (fun i => (|g i|) ^ 2) := by
        have he : (fun i => (|g i|) ^ 2) = Audit.A2599.auditNormSq g := by
          funext i
          exact (eNorm g i).symm
        rw [he]
        exact hg
      have hc := hs.2 hf' hg'
      unfold Audit.A2599s16.cond_5_5 at hc
      have he : (∑' i : ℕ, Audit.A2599.auditCond a A f g i) =
          ∑' i : ℕ, (A * g i - f i) * (f i - a * g i) := by
        apply tsum_congr
        intro i
        rw [eCond]
      rw [he]
      exact hc

end Sub.S2599s16
