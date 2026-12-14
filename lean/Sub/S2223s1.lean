import Mathlib
import Audit.A2223
import Audit.A2223s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2223s1

theorem solution : Audit.A2223.claim_1 ↔ Audit.A2223s1.claim_1 := by
  constructor
  · intro h
    unfold Audit.A2223.claim_1 Audit.A2223.printedPoly at h
    norm_num at h
  · rintro ⟨hchar, v, hv0, hmul⟩
    have hmonic : (Matrix.charpoly Audit.A2223s1.hermitianAdjacencyModifiedCycleFive).Monic :=
      Matrix.charpoly_monic _
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff 5) hchar
    simp only [← Polynomial.C_pow, Polynomial.coeff_C_mul] at hcoeff
    have hrhs5 : (Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 5 * Polynomial.X + 2 : Polynomial ℂ).coeff 5 = 1 := by
      norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
        Polynomial.coeff_one]
    rw [hrhs5] at hcoeff
    have hcoeffne : (Matrix.charpoly Audit.A2223s1.hermitianAdjacencyModifiedCycleFive).coeff 5 ≠ 0 := by
      intro hz
      rw [hz] at hcoeff
      norm_num at hcoeff
    have hleR : (Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 5 * Polynomial.X + 2 : Polynomial ℂ).natDegree ≤ 5 := by
      compute_degree!
    have hnat := congrArg Polynomial.natDegree hchar
    rw [← Polynomial.C_pow,
      Polynomial.natDegree_C_mul (show ((-1 : ℂ) ^ 5) ≠ 0 by norm_num)] at hnat
    have hle : (Matrix.charpoly Audit.A2223s1.hermitianAdjacencyModifiedCycleFive).natDegree ≤ 5 := by
      rw [hnat]
      exact hleR
    have hge : 5 ≤ (Matrix.charpoly Audit.A2223s1.hermitianAdjacencyModifiedCycleFive).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeffne
    have hdeg : (Matrix.charpoly Audit.A2223s1.hermitianAdjacencyModifiedCycleFive).natDegree = 5 :=
      le_antisymm hle hge
    have hcoeff1 : (Matrix.charpoly Audit.A2223s1.hermitianAdjacencyModifiedCycleFive).coeff 5 = 1 := by
      have hlead := hmonic.coeff_natDegree
      rw [hdeg] at hlead
      exact hlead
    rw [hcoeff1] at hcoeff
    norm_num at hcoeff

end Sub.S2223s1
