import Mathlib
import Audit.A3267
import Audit.A3267s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3267s2

theorem solution : Audit.A3267.claim_2 ↔ Audit.A3267s2.claim_1 := by
  have key : ∀ x : Fin 3 → ℚ,
      (40 * x 0 - 15 * x 2 = 0 ∧ 40 * x 0 - 15 * x 1 = 0) ↔
        ∃ c : ℚ, x = c • ![3, 8, 8] := by
    intro x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨x 0 / 3, ?_⟩
      funext i
      fin_cases i <;> simp <;> ring_nf <;> linarith
    · rintro ⟨c, rfl⟩
      constructor <;> simp <;> ring
  have hmul : ∀ x : Fin 3 → ℚ,
      Matrix.mulVec Audit.A3267s2.mat1 x = 0 ↔
        (40 * x 0 - 15 * x 2 = 0 ∧ 40 * x 0 - 15 * x 1 = 0) := by
    intro x
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [Audit.A3267s2.mat1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      funext i
      fin_cases i <;>
        simp [Audit.A3267s2.mat1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        linarith
  have h1 : Audit.A3267.claim_2 := by
    refine ⟨key, by norm_num, by norm_num⟩
  have h2 : Audit.A3267s2.claim_1 := by
    refine ⟨?_, ?_, ?_, ⟨rfl, rfl, rfl⟩⟩
    · funext i
      fin_cases i <;>
        simp [Audit.A3267s2.mat1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    · intro x
      exact (hmul x).trans (key x)
    · funext i
      fin_cases i <;> simp <;> norm_num
  exact ⟨fun _ => h2, fun _ => h1⟩

end Sub.S3267s2
