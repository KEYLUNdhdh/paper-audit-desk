import Mathlib
import Audit.A3110
import Audit.A3110s6

set_option autoImplicit false

namespace Sub.S3110s6

theorem solution : Audit.A3110.claim_6 ↔ Audit.A3110s6.claim_1 := by
  constructor
  · intro h6 n A hdet
    obtain ⟨B, hprop, huniq, hint⟩ := h6 n A hdet
    obtain ⟨hCB, hBC⟩ := hprop
    have hC : (Int.castRingHom ℚ).mapMatrix A = A.map (fun x => (x : ℚ)) := by
      ext i j
      simp [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [hC] at hCB hBC huniq
    refine ⟨B, ⟨⟨?_, hCB⟩, hint⟩, ?_⟩
    · rw [hCB, hBC]
    · intro B' hB'
      obtain ⟨⟨hcomm, hCB'⟩, hint'⟩ := hB'
      apply huniq B'
      · exact hCB'
      · rw [← hcomm]
        exact hCB'
  · intro h1 n A hdet
    obtain ⟨B, hB, huniq1⟩ := h1 A hdet
    obtain ⟨⟨hcomm, hCB⟩, hint⟩ := hB
    have hC : (Int.castRingHom ℚ).mapMatrix A = A.map (fun x => (x : ℚ)) := by
      ext i j
      simp [RingHom.mapMatrix_apply, Matrix.map_apply]
    have hCB' : (Int.castRingHom ℚ).mapMatrix A * B = (A.det : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      rw [hC]
      exact hCB
    have hBC : B * (Int.castRingHom ℚ).mapMatrix A = (A.det : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      rw [hC, ← hcomm]
      exact hCB
    refine ⟨B, ⟨hCB', hBC⟩, ?_, hint⟩
    intro D hCD hDC
    have hdetQ : (A.det : ℚ) ≠ 0 := by
      exact_mod_cast hdet
    have hsmul : (A.det : ℚ) • D = (A.det : ℚ) • B := by
      calc (A.det : ℚ) • D = ((A.det : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) * D := by
            simp [Matrix.smul_mul]
        _ = (B * (Int.castRingHom ℚ).mapMatrix A) * D := by
            rw [hBC]
        _ = B * ((Int.castRingHom ℚ).mapMatrix A * D) := by
            rw [Matrix.mul_assoc]
        _ = B * ((A.det : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) := by
            rw [hCD]
        _ = (A.det : ℚ) • B := by
            simp [Matrix.mul_smul]
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) hsmul
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hdetQ hij

end Sub.S3110s6
