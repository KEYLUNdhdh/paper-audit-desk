import Mathlib
import Audit.A3522
import Audit.A3522s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3522s10

open scoped Matrix

theorem solution : Audit.A3522.claim_10 ↔ Audit.A3522s10.claim_1 := by
  have key : ∀ {d : ℕ} (x y : Fin d → ℝ), Audit.A3522s10.inn x y = x ⬝ᵥ y := fun x y => rfl
  constructor
  · intro h a d N v G ha0 ha1 hnorm hoff hadj s hs
    have hEq : Audit.A3522.IsEquiangularVecs a v := by
      refine ⟨fun i => by rw [← key]; exact hnorm i, ?_⟩
      intro i j hij
      rcases hoff i j hij with h1 | h1
      · have hd : v i ⬝ᵥ v j = a := by rw [← key]; exact h1
        rw [hd]
        exact abs_of_pos ha0
      · have hd : v i ⬝ᵥ v j = -a := by rw [← key]; exact h1
        rw [hd, abs_neg]
        exact abs_of_pos ha0
    have hK : (Audit.A3522.assocGraph a v).IsClique (s : Set (Fin N)) := by
      intro i hi j hj hij
      have hAdj : G.Adj i j := hs hi hj hij
      have hd : v i ⬝ᵥ v j = -a := by
        rw [← key]
        exact (hadj i j hij).mp hAdj
      exact ⟨hij, hd⟩
    exact h a ha0 ha1 d N v hEq s hK
  · intro h α hα0 hα1 d N v hEq K hK
    have hnorm : ∀ i, Audit.A3522s10.inn (v i) (v i) = 1 := fun i => by
      rw [key]
      exact hEq.1 i
    have hoff : ∀ i j, i ≠ j →
        Audit.A3522s10.inn (v i) (v j) = α ∨ Audit.A3522s10.inn (v i) (v j) = -α := by
      intro i j hij
      rw [key]
      rcases eq_or_eq_neg_of_abs_eq (hEq.2 i j hij) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
    have hadj : ∀ i j, i ≠ j →
        ((Audit.A3522.assocGraph α v).Adj i j ↔ Audit.A3522s10.inn (v i) (v j) = -α) := by
      intro i j hij
      rw [key]
      constructor
      · intro hAdj
        exact hAdj.2
      · intro hd
        exact ⟨hij, hd⟩
    exact h α d N v (Audit.A3522.assocGraph α v) hα0 hα1 hnorm hoff hadj K hK

end Sub.S3522s10
