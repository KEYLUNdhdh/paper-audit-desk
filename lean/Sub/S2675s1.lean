import Mathlib
import Audit.A2675
import Audit.A2675s1

set_option autoImplicit false

namespace Sub.S2675s1

theorem solution : Audit.A2675.claim_1 ↔ Audit.A2675s1.claim_1 := by
  constructor
  · intro h
    exact absurd h Audit.A2675.refute_claim_1
  · intro h
    exfalso
    let φ : Fin 2 → ℝ → ℝ := ![fun _ => (1 : ℝ), fun x => x]
    have hsmooth : ∀ i : Fin 2, ∀ k : ℕ, ContDiff ℝ k (φ i) := by
      intro i k
      fin_cases i
      · exact contDiff_const
      · exact contDiff_id
    have hw : ∀ t : Fin 2 → ℝ,
        (∀ j : Fin 2, t j ∈ Set.Icc (0 : ℝ) 1) →
        Matrix.det (fun i s => iteratedDeriv s.val (φ i) (t s)) ≠ 0 := by
      intro t _
      have hmat : (fun i s => iteratedDeriv s.val (φ i) (t s)) =
          Matrix.of ![![(1 : ℝ), 0], ![t 0, 1]] := by
        ext i s
        fin_cases i <;> fin_cases s <;> simp [φ, iteratedDeriv_one]
      rw [hmat, Matrix.det_fin_two]
      simp
    rcases h 2 φ ⟨1, rfl⟩ hsmooth hw with ⟨c, C, hc, _hcC, hbound⟩
    let t : Fin 2 → ℝ := ![0, 1]
    have ht : ∀ j : Fin 2, t j ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      fin_cases j <;> simp [t]
    have hb := (hbound t ht).1
    have hdet : Matrix.det (fun i j => deriv (φ i) (t j)) = 0 := by
      have hmat : (fun i j => deriv (φ i) (t j)) =
          Matrix.of ![![(0 : ℝ), 0], ![1, 1]] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [φ]
      rw [hmat, Matrix.det_fin_two]
      simp
    have hprod : (∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (fun j => j ≠ i), |t i - t j|) = 1 := by
      rw [Fin.prod_univ_two]
      have h0 : Finset.univ.filter (fun j : Fin 2 => j ≠ (0 : Fin 2)) = {1} := by decide
      have h1 : Finset.univ.filter (fun j : Fin 2 => j ≠ (1 : Fin 2)) = {0} := by decide
      rw [h0, h1]
      simp [t]
    rw [hdet, hprod] at hb
    simp at hb
    linarith

end Sub.S2675s1
