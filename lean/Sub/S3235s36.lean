import Mathlib
import Audit.A3235
import Audit.A3235s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s36

theorem solution : Audit.A3235.claim_36 ↔ Audit.A3235s36.claim_1 := by
  have g2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have g3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have g4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have g5 : Real.Gamma (5 : ℝ) = 24 := by
    rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hA : ¬ Audit.A3235.claim_36 := by
    intro h
    have h1 := h 1 2 (fun _ _ => (2 : ℝ)) (by intro i j; norm_num) 1 (by norm_num)
      (show Fin 1 → Fin 2 from fun j => ⟨j.val, Nat.lt_trans j.isLt (by norm_num)⟩)
      (by intro j; rfl)
    simp only [Audit.A3235.fR, Audit.A3235.productR, Audit.A3235.rowMass,
      Audit.A3235.colMass, Audit.A3235.mbetaR, Audit.A3235.factorR,
      Audit.A3235.scaledR, Audit.A3235.transR, Audit.A3235.betaRows,
      Audit.A3235.factorsR, Audit.A3235.degreeR, Fin.prod_univ_two,
      Fin.prod_univ_one, Fin.sum_univ_two, Fin.sum_univ_one] at h1
    norm_num [g2, g3, g4, g5] at h1
  have hB : ¬ Audit.A3235s36.claim_1 := by
    intro h
    have e1 : Finset.Icc 1 1 = {1} := by decide
    have e2 : Finset.Icc 1 2 = {1, 2} := by decide
    have h1 := h 1 2 (fun _ _ => (2 : ℝ)) 1
      (by intro i hi j hj; norm_num) (by norm_num)
    simp only [Audit.A3235s36.fFun, Audit.A3235s36.bellFun] at h1
    rw [e1, e2] at h1
    simp only [Finset.prod_insert, Finset.sum_insert, Finset.prod_singleton,
      Finset.sum_singleton] at h1
    norm_num [g2, g3, g4, g5] at h1
  exact ⟨fun h => absurd h hA, fun h => absurd h hB⟩

end Sub.S3235s36
