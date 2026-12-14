import Mathlib
import Audit.A3374
import Audit.A3374s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3374s30

theorem solution : Audit.A3374.claim_30 ↔ Audit.A3374s30.claim_1 := by
  constructor
  · intro h
    exfalso
    let A : Audit.A3374.SgM (Fin 2) := !![0, 1; 1, 0]
    have hA : Audit.A3374.sgPath A 0 := by
      refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
      · refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩
        · fin_cases i <;> simp [A]
        · fin_cases i <;> fin_cases j <;> simp [A]
        · fin_cases i <;> fin_cases j <;> simp [A, Audit.A3374.sgEntry, Audit.A3374.sgSign]
      · simp only [Audit.A3374.sgNegEdges, Fin.sum_univ_two, A,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        norm_num
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [A, Audit.A3374.sgNext]
    have hy := (h 2 2 0 0 A A (le_refl 2) (le_refl 2) hA hA).1 (1, 1)
    have hend : Audit.A3374.sgEndPair ((1 : Fin 2), (1 : Fin 2)) := ⟨rfl, rfl⟩
    have hy2 := hy.1 hend
    simp [Audit.A3374.sgPC, Audit.A3374.sgI] at hy2
    norm_num at hy2
  · intro h
    exfalso
    rcases h 2 2 0 0 (le_refl 2) (le_refl 2) (by norm_num) (by norm_num) with ⟨lam, _, _, hlam, h22, _⟩
    have h1 := hlam 2 (by norm_num) (le_refl 2) 2 (by norm_num) (le_refl 2)
    rw [h22] at h1
    norm_num at h1

end Sub.S3374s30
