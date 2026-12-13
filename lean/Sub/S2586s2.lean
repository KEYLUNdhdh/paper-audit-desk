import Mathlib
import Audit.A2586
import Audit.A2586s2

set_option autoImplicit false

namespace Sub.S2586s2

theorem solution : Audit.A2586.claim_2 ↔ Audit.A2586s2.claim_1 := by
  have hcol : ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n),
      Audit.A2586.colBlock W i = Audit.A2586s2.colOuter W i := by
    intro n W i
    ext a b
    simp [Audit.A2586.colBlock, Audit.A2586.colVec, Audit.A2586s2.colOuter, i.isLt]
  have hweigh : ∀ (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ),
      Audit.A2586.weighIs (Fin n) k W ↔ Audit.A2586s2.IsWeighingMatrix n k W := by
    intro n k W
    constructor
    · intro h
      refine ⟨?_, h.2⟩
      intro a b
      rcases h.1 a b with hh | hh | hh
      · exact Or.inr (Or.inr hh)
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
    · intro h
      refine ⟨?_, h.2⟩
      intro a b
      rcases h.1 a b with hh | hh | hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hh)
      · exact Or.inl hh
  constructor
  · intro h n k W hW
    obtain ⟨h1, h2, h3, h4⟩ := h n k W ((hweigh n k W).mpr hW)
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
    · have hsum : (∑ i : Fin n, Audit.A2586s2.colOuter W i) =
          ∑ i : Fin n, Audit.A2586.colBlock W i :=
        Finset.sum_congr rfl (fun i _ => (hcol n W i).symm)
      rw [hsum]
      exact h4
  · intro h n k W hW
    obtain ⟨h1, h2, h3, h4⟩ := h n k W ((hweigh n k W).mp hW)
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
    · have hsum : (∑ i : Fin n, Audit.A2586.colBlock W i) =
          ∑ i : Fin n, Audit.A2586s2.colOuter W i :=
        Finset.sum_congr rfl (fun i _ => hcol n W i)
      rw [hsum]
      exact h4

end Sub.S2586s2
