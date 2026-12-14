import Mathlib
import Audit.A3591
import Audit.A3591s62

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3591s62

theorem solution : Audit.A3591.claim_62 ↔ Audit.A3591s62.claim_1 := by
  refine iff_of_false ?_ ?_
  · intro h
    let A : Audit.A3591.SgM (Fin 3) := Matrix.of fun i j => if i = j then 0 else 1
    let H : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i e => if i = e then 1 else if e = i + 1 then -1 else 0
    have hPos : Audit.A3591.sgPositive A := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        simp [A]
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [A]
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [A, Audit.A3591.sgEntry, Audit.A3591.sgSign]
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [A]
    have hInc : Audit.A3591.sgInc A H := by
      refine ⟨hPos.1, ?_, ?_, ?_⟩
      · intro i e
        fin_cases i <;> fin_cases e <;> simp [H, Audit.A3591.sgEntry, Audit.A3591.sgSign]
      · intro e
        fin_cases e <;> simp [H, Fin.sum_univ_three] <;> norm_num
      · intro i j hij
        refine ⟨?_, ?_⟩
        · fin_cases i <;> fin_cases j <;> simp_all [A, H, Fin.sum_univ_three] <;> norm_num
        · intro e he1 he2
          fin_cases i <;> fin_cases j <;> fin_cases e <;>
            simp_all [A, H] <;> norm_num
    have hLine : Audit.A3591.sgLine H = Audit.A3591.sgUL H := by
      ext e f
      fin_cases e <;> fin_cases f <;>
        simp [Audit.A3591.sgLine, Audit.A3591.sgUL, H, Fin.sum_univ_three] <;> norm_num
    have hBip := (h (Fin 3) (Fin 3) A H hPos hInc hLine).1
    let v : ℕ → Fin 3 := fun k => ⟨k % 3, Nat.mod_lt _ (by decide)⟩
    have hCyc : Audit.A3591.sgCycle A 3 v := by
      refine ⟨le_rfl, rfl, ?_, ?_⟩
      · intro i hi j hj hij
        simp only [Set.mem_Iio] at hi hj
        have : i % 3 = j % 3 := Fin.mk.inj hij
        omega
      · intro i hi
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [A, v]
    have hEven : Even 3 := hBip 3 v hCyc
    exact absurd hEven (by decide)
  · intro h
    have := h ⟨Unit, True, True, True, False, True⟩
    exact this.2.1

end Sub.S3591s62
