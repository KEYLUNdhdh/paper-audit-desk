import Mathlib
import Audit.A2586
import Audit.A2586s11

set_option autoImplicit false

namespace Sub.S2586s11

theorem solution : Audit.A2586.claim_11 ↔ Audit.A2586s11.claim_1 := by
  have h1 : ¬ Audit.A2586.claim_11 := Audit.A2586.refute_claim_11
  have h2 : ¬ Audit.A2586s11.claim_1 := by
    intro h
    have hne : (!![1] : Matrix (Fin 1) (Fin 1) ℤ) ≠ !![-1] := by
      intro heq
      have hh := congrFun (congrFun heq 0) 0
      exact absurd hh (by decide)
    have hw1 : Audit.A2586s11.IsWeighingMatrix 1 1 (!![1] : Matrix (Fin 1) (Fin 1) ℤ) := by
      refine ⟨?_, by decide⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    have hw2 : Audit.A2586s11.IsWeighingMatrix 1 1 (!![-1] : Matrix (Fin 1) (Fin 1) ℤ) := by
      refine ⟨?_, by decide⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    have hreal1 : Audit.A2586s11.IsWeighingMatrixReal 1 1
        ((Real.sqrt ((1 : ℕ) : ℝ))⁻¹ •
          (((!![1] : Matrix (Fin 1) (Fin 1) ℤ).map (fun x : ℤ => (x : ℝ))) *
            ((!![-1] : Matrix (Fin 1) (Fin 1) ℤ).map (fun x : ℤ => (x : ℝ))).transpose)) := by
      have hm : ((Real.sqrt ((1 : ℕ) : ℝ))⁻¹ •
          (((!![1] : Matrix (Fin 1) (Fin 1) ℤ).map (fun x : ℤ => (x : ℝ))) *
            ((!![-1] : Matrix (Fin 1) (Fin 1) ℤ).map (fun x : ℤ => (x : ℝ))).transpose)) =
          (!![(-1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
      rw [hm]
      refine ⟨?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
    have hreal2 : Audit.A2586s11.IsWeighingMatrixReal 1 1
        ((Real.sqrt ((1 : ℕ) : ℝ))⁻¹ •
          (((!![-1] : Matrix (Fin 1) (Fin 1) ℤ).map (fun x : ℤ => (x : ℝ))) *
            ((!![1] : Matrix (Fin 1) (Fin 1) ℤ).map (fun x : ℤ => (x : ℝ))).transpose)) := by
      have hm : ((Real.sqrt ((1 : ℕ) : ℝ))⁻¹ •
          (((!![-1] : Matrix (Fin 1) (Fin 1) ℤ).map (fun x : ℤ => (x : ℝ))) *
            ((!![1] : Matrix (Fin 1) (Fin 1) ℤ).map (fun x : ℤ => (x : ℝ))).transpose)) =
          (!![(-1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
      rw [hm]
      refine ⟨?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
    have hu1 : Audit.A2586s11.IsUnbiased 1 1
        (!![1] : Matrix (Fin 1) (Fin 1) ℤ) !![-1] := ⟨hw1, hw2, hreal1⟩
    have hu2 : Audit.A2586s11.IsUnbiased 1 1
        (!![-1] : Matrix (Fin 1) (Fin 1) ℤ) !![1] := ⟨hw2, hw1, hreal2⟩
    have hex : Audit.A2586s11.ExistsMutuallyUnbiasedWeighingMatrices 2 1 1 := by
      refine ⟨{!![1], !![-1]}, Finset.card_pair hne, ?_, ?_⟩
      · intro W hW
        simp only [Finset.mem_insert, Finset.mem_singleton] at hW
        rcases hW with rfl | rfl
        · exact hw1
        · exact hw2
      · intro W₁ hW₁ W₂ hW₂ hne12
        simp only [Finset.mem_insert, Finset.mem_singleton] at hW₁ hW₂
        rcases hW₁ with rfl | rfl <;> rcases hW₂ with rfl | rfl
        · exact absurd rfl hne12
        · exact hu1
        · exact hu2
        · exact absurd rfl hne12
    have hb := (h 2 1 1 (by norm_num) (by norm_num) (by norm_num) hex).1
    norm_num at hb
  constructor
  · intro hh
    exact absurd hh h1
  · intro hh
    exact absurd hh h2

end Sub.S2586s11
