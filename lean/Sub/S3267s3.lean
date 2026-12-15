import Mathlib
import Audit.A3267
import Audit.A3267s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3267s3

theorem solution : Audit.A3267.claim_3 ↔ Audit.A3267s3.claim_1 := by
  have h3 : Audit.A3267.claim_3 := by
    unfold Audit.A3267.claim_3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hx
        refine ⟨x 0 / 28, ?_⟩
        funext i
        fin_cases i <;> simp <;> linarith
      · intro hx
        obtain ⟨c, hc⟩ := hx
        rw [hc]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  have h1 : Audit.A3267s3.claim_1 := by
    unfold Audit.A3267s3.claim_1
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [Audit.A3267s3.mat1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · intro x
      constructor
      · intro hx
        have hx0 := congrFun hx 0
        have hx1 := congrFun hx 1
        simp [Audit.A3267s3.mat1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hx0 hx1
        refine ⟨x 1 / 8, ?_⟩
        funext i
        fin_cases i <;> simp <;> linarith
      · intro hx
        obtain ⟨c, hc⟩ := hx
        rw [hc]
        funext i
        fin_cases i <;> simp [Audit.A3267s3.mat1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    · funext i
      fin_cases i <;> simp <;> norm_num
    · exact ⟨rfl, rfl, rfl⟩
  exact ⟨fun _ => h1, fun _ => h3⟩

end Sub.S3267s3
