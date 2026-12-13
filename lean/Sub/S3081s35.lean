import Mathlib
import Audit.A3081
import Audit.A3081s35

set_option autoImplicit false

namespace Sub.S3081s35

theorem solution : Audit.A3081.claim_35 ↔ Audit.A3081s35.claim_1 := by
  constructor
  · intro h35
    exfalso
    have hmove : Audit.A3081.moveF 4 1 (Audit.A3081.triangle 7 {4, 2, 3}) =
        Audit.A3081.triangle 7 {1, 2, 3} := by decide
    have hne : Audit.A3081.triangle 7 {4, 2, 3} ≠ Audit.A3081.triangle 7 {1, 2, 3} := by decide
    have huniform : Audit.A3081.uniformFam 7 3 (Audit.A3081.triangle 7 {4, 2, 3}) := by
      have key : Audit.A3081.triangle 7 {4, 2, 3} ⊆
          Audit.A3081.layer (Audit.A3081.initialN 7) 3 := by decide
      exact key
    have hmeet : Audit.A3081.meetsFam (Audit.A3081.triangle 7 {4, 2, 3}) := by
      have key : ∀ A ∈ Audit.A3081.triangle 7 {4, 2, 3},
          ∀ B ∈ Audit.A3081.triangle 7 {4, 2, 3}, ¬Disjoint A B := by decide
      exact key
    have hmem : ({4, 2, 5} : Finset ℕ) ∈
        Audit.A3081.triangle 7 {4, 2, 3} \ Audit.A3081.triangle 7 {1, 2, 3} := by decide
    have hconcl := h35 7 (by decide) 4 (by decide) 1 (by decide) (by decide) {1, 2, 3}
      (by decide) (by decide) (by decide) (Audit.A3081.triangle 7 {4, 2, 3})
      huniform hmeet hmove hne 2 3 (by decide) 5 (by decide) hmem 6 (by decide) 7 (by decide)
    have hfalse : ¬(Audit.A3081.triangle 7 {1, 2, 3} =
        Audit.A3081.triangle 7 {4, 2, 3}) := by decide
    exact hfalse hconcl.2.2
  · intro h1
    exfalso
    have hne : Audit.A3081s35.Kfam 7 {4, 2, 3} ≠ Audit.A3081s35.Kfam 7 {1, 2, 3} := by decide
    have hspec := h1 7 4 1 2 3 (Audit.A3081s35.Kfam 7 {1, 2, 3})
      (Audit.A3081s35.Kfam 7 {4, 2, 3}) {1, 2, 3} ((Finset.Icc 1 7) \ {1, 2, 3})
      rfl rfl rfl (by decide) (by decide) hne
    obtain ⟨Z, -, -, -, -, -, -, -, -, -, -, -, -, hG, -⟩ := hspec
    have hmem : ({1, 2, 5} : Finset ℕ) ∈ Audit.A3081s35.Kfam 7 {1, 2, 3} := by decide
    have hnot : ({1, 2, 5} : Finset ℕ) ∉ Audit.A3081s35.Kfam 7 {4, 2, 3} := by decide
    rw [hG] at hmem
    exact hnot hmem

end Sub.S3081s35
