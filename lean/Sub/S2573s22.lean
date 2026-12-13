import Mathlib
import Audit.A2573
import Audit.A2573s22

set_option autoImplicit false

namespace Sub.S2573s22

theorem solution : Audit.A2573.claim_22 ↔ Audit.A2573s22.claim_1 := by
  constructor
  · intro _
    unfold Audit.A2573s22.claim_1
    have key : ∀ c : ℝ, (∑ _i : Fin (10 ^ 6), c) / (10 ^ 6 : ℝ) = c := by
      intro c
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp <;> ring
    refine ⟨fun i => if i.val = 0 then 12 else if i.val = 1 then 49 else 25,
      fun _ => 78.87, fun _ => 47.52, fun _ => 60.62,
      ⟨⟨0, by norm_num⟩, by simp⟩, ?_, ⟨⟨1, by norm_num⟩, by simp⟩, ?_, key _, key _, key _⟩
    · intro i
      dsimp only
      split_ifs <;> omega
    · intro i
      dsimp only
      split_ifs <;> omega
  · intro _
    exact Audit.A2573.prove_claim_22

end Sub.S2573s22
