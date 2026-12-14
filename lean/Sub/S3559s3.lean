import Mathlib
import Audit.A3559
import Audit.A3559s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3559s3

theorem solution : Audit.A3559.claim_3 ↔ Audit.A3559s3.claim_1 := by
  constructor
  · intro _
    intro L h Q Qt _
    refine ⟨Audit.A3559s3.sh h Q * Audit.A3559s3.sh (-h) Qt - Audit.A3559s3.sh (-h) Q * Audit.A3559s3.sh h Qt, 1, one_ne_zero, ?_⟩
    simp
  · intro _
    intro L hbar c hc Q Qt hyp
    have h0 : ∀ p : Polynomial ℂ, Audit.A3559.shiftP 0 p = p := by
      intro p
      simp [Audit.A3559.shiftP]
    have hmul : ∀ (t : ℂ) (p q : Polynomial ℂ), Audit.A3559.shiftP t (p * q) = Audit.A3559.shiftP t p * Audit.A3559.shiftP t q := by
      intro t p q
      simp [Audit.A3559.shiftP, Polynomial.mul_comp]
    have hsub : ∀ (t : ℂ) (p q : Polynomial ℂ), Audit.A3559.shiftP t (p - q) = Audit.A3559.shiftP t p - Audit.A3559.shiftP t q := by
      intro t p q
      simp [Audit.A3559.shiftP, Polynomial.sub_comp]
    have hcomp : ∀ (t s : ℂ) (p : Polynomial ℂ), Audit.A3559.shiftP t (Audit.A3559.shiftP s p) = Audit.A3559.shiftP (s + t) p := by
      intro t s p
      unfold Audit.A3559.shiftP
      rw [Polynomial.comp_assoc]
      congr 1
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_add]
      ring
    have hW1 : Audit.A3559.shiftP hbar Q * Qt - Q * Audit.A3559.shiftP hbar Qt = Polynomial.C c * Audit.A3559.shiftP (hbar / 2) (Polynomial.X ^ L) := by
      have h := congrArg (Audit.A3559.shiftP (hbar / 2)) hyp
      have hL : Audit.A3559.shiftP (hbar / 2) (Polynomial.C c * Polynomial.X ^ L) = Polynomial.C c * Audit.A3559.shiftP (hbar / 2) (Polynomial.X ^ L) := by
        simp [Audit.A3559.shiftP, Polynomial.mul_comp, Polynomial.C_comp]
      have hR : Audit.A3559.shiftP (hbar / 2) (Audit.A3559.shiftP (hbar / 2) Q * Audit.A3559.shiftP (-(hbar / 2)) Qt - Audit.A3559.shiftP (-(hbar / 2)) Q * Audit.A3559.shiftP (hbar / 2) Qt) = Audit.A3559.shiftP hbar Q * Qt - Q * Audit.A3559.shiftP hbar Qt := by
        rw [hsub, hmul, hmul, hcomp, hcomp, hcomp, hcomp, show hbar / 2 + hbar / 2 = hbar by ring, show (-(hbar / 2)) + hbar / 2 = (0 : ℂ) by ring, h0, h0]
      rw [hL, hR] at h
      exact h.symm
    have hW2 : Q * Audit.A3559.shiftP (-hbar) Qt - Audit.A3559.shiftP (-hbar) Q * Qt = Polynomial.C c * Audit.A3559.shiftP (-(hbar / 2)) (Polynomial.X ^ L) := by
      have h := congrArg (Audit.A3559.shiftP (-(hbar / 2))) hyp
      have hL : Audit.A3559.shiftP (-(hbar / 2)) (Polynomial.C c * Polynomial.X ^ L) = Polynomial.C c * Audit.A3559.shiftP (-(hbar / 2)) (Polynomial.X ^ L) := by
        simp [Audit.A3559.shiftP, Polynomial.mul_comp, Polynomial.C_comp]
      have hR : Audit.A3559.shiftP (-(hbar / 2)) (Audit.A3559.shiftP (hbar / 2) Q * Audit.A3559.shiftP (-(hbar / 2)) Qt - Audit.A3559.shiftP (-(hbar / 2)) Q * Audit.A3559.shiftP (hbar / 2) Qt) = Q * Audit.A3559.shiftP (-hbar) Qt - Audit.A3559.shiftP (-hbar) Q * Qt := by
        rw [hsub, hmul, hmul, hcomp, hcomp, hcomp, hcomp, show hbar / 2 + (-(hbar / 2)) = (0 : ℂ) by ring, show (-(hbar / 2)) + (-(hbar / 2)) = -hbar by ring, h0, h0]
      rw [hL, hR] at h
      exact h.symm
    have hcP : Polynomial.C c ≠ 0 := by
      simp [hc]
    have hcC : Polynomial.C c * Polynomial.C c⁻¹ = 1 := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1]
    have hRHS : Polynomial.C c * ((Polynomial.C c⁻¹ * (Audit.A3559.shiftP hbar Q * Audit.A3559.shiftP (-hbar) Qt - Audit.A3559.shiftP (-hbar) Q * Audit.A3559.shiftP hbar Qt)) * Q) = (Audit.A3559.shiftP hbar Q * Audit.A3559.shiftP (-hbar) Qt - Audit.A3559.shiftP (-hbar) Q * Audit.A3559.shiftP hbar Qt) * Q := by
      calc Polynomial.C c * ((Polynomial.C c⁻¹ * (Audit.A3559.shiftP hbar Q * Audit.A3559.shiftP (-hbar) Qt - Audit.A3559.shiftP (-hbar) Q * Audit.A3559.shiftP hbar Qt)) * Q) = (Polynomial.C c * Polynomial.C c⁻¹) * (Audit.A3559.shiftP hbar Q * Audit.A3559.shiftP (-hbar) Qt - Audit.A3559.shiftP (-hbar) Q * Audit.A3559.shiftP hbar Qt) * Q := by ring
        _ = (Audit.A3559.shiftP hbar Q * Audit.A3559.shiftP (-hbar) Qt - Audit.A3559.shiftP (-hbar) Q * Audit.A3559.shiftP hbar Qt) * Q := by rw [hcC]; ring
    show Audit.A3559.shiftP (hbar / 2) (Polynomial.X ^ L) * Audit.A3559.shiftP (-hbar) Q + Audit.A3559.shiftP (-(hbar / 2)) (Polynomial.X ^ L) * Audit.A3559.shiftP hbar Q = (Polynomial.C c⁻¹ * (Audit.A3559.shiftP hbar Q * Audit.A3559.shiftP (-hbar) Qt - Audit.A3559.shiftP (-hbar) Q * Audit.A3559.shiftP hbar Qt)) * Q
    apply mul_left_cancel₀ hcP
    rw [hRHS]
    have hexp : Polynomial.C c * (Audit.A3559.shiftP (hbar / 2) (Polynomial.X ^ L) * Audit.A3559.shiftP (-hbar) Q + Audit.A3559.shiftP (-(hbar / 2)) (Polynomial.X ^ L) * Audit.A3559.shiftP hbar Q) = (Polynomial.C c * Audit.A3559.shiftP (hbar / 2) (Polynomial.X ^ L)) * Audit.A3559.shiftP (-hbar) Q + (Polynomial.C c * Audit.A3559.shiftP (-(hbar / 2)) (Polynomial.X ^ L)) * Audit.A3559.shiftP hbar Q := by ring
    rw [hexp, ← hW1, ← hW2]
    ring

end Sub.S3559s3
