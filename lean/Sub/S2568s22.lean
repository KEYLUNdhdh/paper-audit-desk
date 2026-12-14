import Mathlib
import Audit.A2568
import Audit.A2568s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2568s22

theorem solution : Audit.A2568.claim_22 ↔ Audit.A2568s22.claim_1 := by
  constructor
  · intro h
    exfalso
    have heval : ∀ z : Audit.A2568.Vec 2,
        MvPolynomial.eval₂ Complex.ofRealHom z
          (MvPolynomial.C (2 : ℝ) : Audit.A2568.Multi 2) = 2 := by
      intro z
      simp
    have hstab : Audit.A2568.realStable
        (MvPolynomial.C (2 : ℝ) : Audit.A2568.Multi 2) := by
      intro z hz
      rw [heval z]
      norm_num
    have hdeg : (MvPolynomial.C (2 : ℝ) : Audit.A2568.Multi 2).totalDegree = 0 := by
      simp only [MvPolynomial.totalDegree_C]
    obtain ⟨A, B, C, hA, hB, hC, s, hs, hdet⟩ :=
      h (MvPolynomial.C (2 : ℝ) : Audit.A2568.Multi 2) 0 hstab hdeg
    have key : ∀ M : Matrix (Fin 0) (Fin 0) ℂ, M.det = 1 := by
      intro M
      simp
    have h0 := hdet 0
    rw [heval 0, key] at h0
    rcases hs with hs | hs <;> rw [hs] at h0 <;> norm_num at h0
  · intro h
    exfalso
    have heval : ∀ z₁ z₂ : ℂ,
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![z₁, z₂]
          (MvPolynomial.C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 2 := by
      intro z₁ z₂
      simp
    have hstab : Audit.A2568s22.IsRealStable2
        (MvPolynomial.C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) := by
      intro z₁ z₂ h1 h2
      rw [heval z₁ z₂]
      norm_num
    have hdeg : (MvPolynomial.C (2 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := by
      simp only [MvPolynomial.totalDegree_C]
    obtain ⟨A, B, C, hA, hB, hC, hdet⟩ :=
      h (MvPolynomial.C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) 0 hstab hdeg
    have key : ∀ M : Matrix (Fin 0) (Fin 0) ℂ, M.det = 1 := by
      intro M
      simp
    rcases hdet with hdet | hdet
    · have h0 := hdet 0 0
      rw [heval 0 0, key] at h0
      norm_num at h0
    · have h0 := hdet 0 0
      rw [heval 0 0, key] at h0
      norm_num at h0

end Sub.S2568s22
