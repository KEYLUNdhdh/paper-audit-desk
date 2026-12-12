import Mathlib
import Audit.A2586
import Audit.A2586s9

set_option autoImplicit false

namespace Sub.S2586s9

theorem solution : Audit.A2586.claim_9 ↔ Audit.A2586s9.claim_1 := by
  have hA : ¬ Audit.A2586.claim_9 := Audit.A2586.refute_claim_9
  have hB : ¬ Audit.A2586s9.claim_1 := by
    intro h
    have hw1 : Audit.A2586s9.IsWeighingMatrix 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine ⟨?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp
      · simp
    have hw2 : Audit.A2586s9.IsWeighingMatrix 1 1 (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine ⟨?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp
      · simp
    have hu12 : Audit.A2586s9.AreUnbiasedWeighingMatrices 1 1
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine ⟨hw1, hw2, ?_⟩
      have heq : (1 / Real.sqrt ((1 : ℕ) : ℝ)) •
          ((1 : Matrix (Fin 1) (Fin 1) ℝ) *
            Matrix.transpose (-1 : Matrix (Fin 1) (Fin 1) ℝ)) =
          (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        simp
      rw [heq]
      exact hw2
    have hu21 : Audit.A2586s9.AreUnbiasedWeighingMatrices 1 1
        (-1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine ⟨hw2, hw1, ?_⟩
      have heq : (1 / Real.sqrt ((1 : ℕ) : ℝ)) •
          ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *
            Matrix.transpose (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
          (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        simp
      rw [heq]
      exact hw2
    have hne : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ -1 := by
      intro heq0
      have hh := congrFun (congrFun heq0 0) 0
      simp only [Matrix.one_apply_eq, Matrix.neg_apply] at hh
      norm_num at hh
    have hLHS : ∃ S : Finset (Matrix (Fin 1) (Fin 1) ℝ), S.card = 2 ∧
        (∀ W ∈ S, Audit.A2586s9.IsWeighingMatrix 1 1 W) ∧
        (∀ W ∈ S, ∀ V ∈ S, W ≠ V →
          Audit.A2586s9.AreUnbiasedWeighingMatrices 1 1 W V) := by
      refine ⟨{1, -1}, Finset.card_pair hne, ?_, ?_⟩
      · intro W hW
        simp only [Finset.mem_insert, Finset.mem_singleton] at hW
        rcases hW with rfl | rfl
        · exact hw1
        · exact hw2
      · intro W hW V hV hneWV
        simp only [Finset.mem_insert, Finset.mem_singleton] at hW hV
        rcases hW with rfl | rfl <;> rcases hV with rfl | rfl
        · exact absurd rfl hneWV
        · exact hu12
        · exact hu21
        · exact absurd rfl hneWV
    have hiff := h 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨X, hXunit, hAset, -⟩ := hiff.mp hLHS
    have h0mem : (0 : ℝ) ∈ Audit.A2586s9.InnerValues 1 X := by
      rw [hAset]
      simp
    rcases h0mem with ⟨x, hxX, y, hyX, -, hlin⟩
    have hx1 : Audit.A2586s9.InnerVal 1 x x = 1 := hXunit x hxX
    have hy1 : Audit.A2586s9.InnerVal 1 y y = 1 := hXunit y hyX
    unfold Audit.A2586s9.InnerVal at hx1 hy1 hlin
    simp only [Fin.sum_univ_one] at hx1 hy1 hlin
    have hxsq : (x 0) ^ 2 = 1 := by
      rw [pow_two]
      exact hx1
    have hysq : (y 0) ^ 2 = 1 := by
      rw [pow_two]
      exact hy1
    rcases sq_eq_one_iff.mp hxsq with hx1' | hx1' <;>
      rcases sq_eq_one_iff.mp hysq with hy1' | hy1' <;>
      rw [hx1', hy1'] at hlin <;> norm_num at hlin
  exact ⟨fun hh => absurd hh hA, fun hh => absurd hh hB⟩

end Sub.S2586s9
