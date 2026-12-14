import Mathlib
import Audit.A3235
import Audit.A3235s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s32

theorem solution : Audit.A3235.claim_32 ↔ Audit.A3235s32.claim_1 := by
  have hA : ¬Audit.A3235.claim_32 := by
    intro h
    let L : Fin 1 → Fin 3 → ℝ := fun _ j => (j.val : ℝ) + 1
    let w : Fin 2 → ℝ := fun _ => (1 : ℝ) / 2
    let y : Fin 2 → ℝ := fun _ => 1
    let ι : Fin 1 → Fin 3 := fun _ => ⟨0, by omega⟩
    have hi := h (m := 1) (n := 3) (p := 2) L
      (by
        intro i j
        simp [L]
        positivity)
      w y
      (by
        constructor
        · intro k
          simp [w]
          norm_num
        · norm_num [w, Fin.sum_univ_two])
      (by
        intro k
        simp [y])
      ι
      (by
        intro j
        have hj : j.val = 0 := by
          have hlt := j.isLt
          omega
        simp [ι, hj])
    norm_num [Audit.A3235.positiveGrid, Audit.A3235.okWeight,
      Audit.A3235.betaCross, Audit.A3235.betaRows, Audit.A3235.mbetaR,
      Audit.A3235.scaledR, Audit.A3235.gMean, Audit.A3235.meanR,
      Audit.A3235.factorsR, Audit.A3235.factorR, Audit.A3235.transR,
      Audit.A3235.betaConst, Audit.A3235.inverseFactors,
      Audit.A3235.weightedPowers, Audit.A3235.printedDen,
      Audit.A3235.degreeR, L, w, y, ι,
      Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_three,
      Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three,
      Real.Gamma_one, Real.Gamma_nat_eq_factorial] at hi
  have hB : ¬Audit.A3235s32.claim_1 := by
    intro h
    let lam : ℕ → ℕ → ℝ := fun _ j => (j : ℝ)
    let theta : ℕ → ℝ := fun _ => (1 : ℝ) / 2
    let y : ℕ → ℝ := fun _ => 1
    have hi := h 1 3 2 lam theta y (by norm_num) (by norm_num)
      (by
        intro k hk
        constructor <;> norm_num [theta])
      (by
        norm_num [theta, Finset.sum_range_succ])
      (by
        intro i hi j hj
        simp [lam]
        positivity)
      (by
        intro k hk
        norm_num [y])
    norm_num [Audit.A3235s32.bellM, lam, theta, y,
      Finset.prod_range_succ, Finset.sum_range_succ,
      Real.Gamma_one, Real.Gamma_nat_eq_factorial] at hi
  exact ⟨fun h => False.elim (hA h), fun h => False.elim (hB h)⟩

end Sub.S3235s32
