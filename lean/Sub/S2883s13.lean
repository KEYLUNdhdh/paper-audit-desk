import Mathlib
import Audit.A2883
import Audit.A2883s13

set_option autoImplicit false

namespace Sub.S2883s13

theorem solution : Audit.A2883.claim_13 ↔ Audit.A2883s13.claim_1 := by
  constructor
  · intro _ n M hM
    obtain ⟨f, g, hf, hg⟩ := hM
    refine ⟨M.submatrix f g, ⟨f, g, fun a b => rfl⟩, ?_, ?_⟩
    · intro k
      exact hf k
    · intro k l hkl
      exact hg k l hkl
  · intro _ K _ I J M n f g hd hprod
    refine ⟨M.submatrix f g, rfl, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      by_contra hne
      have h0 := hprod a b hne
      have h2 : M (f b) (g a) ≠ 0 := by
        rw [← hab]
        exact hd a
      have h1 : M (f a) (g b) ≠ 0 := by
        rw [hab]
        exact hd b
      rcases mul_eq_zero.mp h0 with h | h
      · exact h1 h
      · exact h2 h
    · intro a b hab
      by_contra hne
      have h0 := hprod a b hne
      have h1 : M (f a) (g b) ≠ 0 := by
        rw [← hab]
        exact hd a
      have h2 : M (f b) (g a) ≠ 0 := by
        rw [hab]
        exact hd b
      rcases mul_eq_zero.mp h0 with h | h
      · exact h1 h
      · exact h2 h
    · intro i
      simp only [Matrix.hadamard_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
      exact mul_ne_zero (hd i) (hd i)
    · intro i j hij
      simp only [Matrix.hadamard_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
      exact hprod i j hij

end Sub.S2883s13
