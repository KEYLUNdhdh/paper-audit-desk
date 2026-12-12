import Mathlib
import Audit.A2596
import Audit.A2596s2

set_option autoImplicit false

namespace Sub.S2596s2

theorem solution : Audit.A2596.claim_2 ↔ Audit.A2596s2.claim_1 := by
  have hcol : ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n),
      Audit.A2596.colBlock W i = Audit.A2596s2.Cmat n W i := by
    intro n W i
    ext a b
    have hi : i.val < n := i.isLt
    simp [Audit.A2596.colBlock, Audit.A2596.colVec, Audit.A2596s2.Cmat, hi]
  constructor
  · intro h n k W hent hprod
    have hW : Audit.A2596.weighIs (Fin n) k W := by
      refine ⟨fun a b => ?_, hprod⟩
      rcases hent a b with hh | hh | hh
      · exact Or.inr (Or.inr hh)
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
    obtain ⟨h1, h2, h3, h4⟩ := h n k W hW
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      rw [← hcol n W i]
      exact h1 i
    · intro i j hij
      rw [← hcol n W i, ← hcol n W j]
      exact h2 i j hij
    · intro i
      rw [← hcol n W i, pow_two]
      exact h3 i
    · have hsum : Finset.sum Finset.univ (fun i => Audit.A2596s2.Cmat n W i) =
          ∑ i : Fin n, Audit.A2596.colBlock W i := by
        apply Finset.sum_congr rfl
        intro i _
        exact (hcol n W i).symm
      rw [hsum]
      exact h4
  · intro h n k W hW
    obtain ⟨hent, hprod⟩ := hW
    have hent2 : ∀ a b, W a b = 1 ∨ W a b = -1 ∨ W a b = 0 := by
      intro a b
      rcases hent a b with hh | hh | hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hh)
      · exact Or.inl hh
    obtain ⟨h1, h2, h3, h4⟩ := h n k W hent2 hprod
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      rw [hcol n W i]
      exact h1 i
    · intro i j hij
      rw [hcol n W i, hcol n W j]
      exact h2 i j hij
    · intro i
      rw [hcol n W i, ← pow_two]
      exact h3 i
    · have hsum : (∑ i : Fin n, Audit.A2596.colBlock W i) =
          Finset.sum Finset.univ (fun i => Audit.A2596s2.Cmat n W i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hcol n W i
      rw [hsum]
      exact h4

end Sub.S2596s2
