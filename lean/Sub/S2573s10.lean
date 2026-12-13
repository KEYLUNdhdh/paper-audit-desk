import Mathlib
import Audit.A2573
import Audit.A2573s10

set_option autoImplicit false

namespace Sub.S2573s10

theorem solution : Audit.A2573.claim_10 ↔ Audit.A2573s10.claim_1 := by
  constructor
  · intro _
    unfold Audit.A2573s10.claim_1
    refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, ?_⟩
    · intro c
      have h1 : Audit.A2573s10.leafPaths Audit.A2573s10.treeFig3 =
          [[Audit.A2573s10.Literal.pos 5, Audit.A2573s10.Literal.pos 3, Audit.A2573s10.Literal.pos 7],
           [Audit.A2573s10.Literal.pos 5, Audit.A2573s10.Literal.pos 3, Audit.A2573s10.Literal.neg 7],
           [Audit.A2573s10.Literal.pos 5, Audit.A2573s10.Literal.neg 3],
           [Audit.A2573s10.Literal.neg 5, Audit.A2573s10.Literal.pos 2],
           [Audit.A2573s10.Literal.neg 5, Audit.A2573s10.Literal.neg 2, Audit.A2573s10.Literal.pos 3, Audit.A2573s10.Literal.pos 6],
           [Audit.A2573s10.Literal.neg 5, Audit.A2573s10.Literal.neg 2, Audit.A2573s10.Literal.pos 3, Audit.A2573s10.Literal.neg 6],
           [Audit.A2573s10.Literal.neg 5, Audit.A2573s10.Literal.neg 2, Audit.A2573s10.Literal.neg 3]] := rfl
      have h2 : Audit.A2573s10.literalCubes =
          [[Audit.A2573s10.Literal.pos 5, Audit.A2573s10.Literal.neg 3],
           [Audit.A2573s10.Literal.pos 5, Audit.A2573s10.Literal.pos 3, Audit.A2573s10.Literal.pos 7],
           [Audit.A2573s10.Literal.pos 5, Audit.A2573s10.Literal.pos 3, Audit.A2573s10.Literal.neg 7],
           [Audit.A2573s10.Literal.neg 5, Audit.A2573s10.Literal.pos 2],
           [Audit.A2573s10.Literal.neg 5, Audit.A2573s10.Literal.neg 2, Audit.A2573s10.Literal.pos 3, Audit.A2573s10.Literal.neg 6],
           [Audit.A2573s10.Literal.neg 5, Audit.A2573s10.Literal.neg 2, Audit.A2573s10.Literal.pos 3, Audit.A2573s10.Literal.pos 6],
           [Audit.A2573s10.Literal.neg 5, Audit.A2573s10.Literal.neg 2, Audit.A2573s10.Literal.neg 3]] := rfl
      rw [h1, h2]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · intro assign c _
      constructor
      · intro h
        exact h
      · intro h
        exact h
  · intro _
    exact Audit.A2573.prove_claim_10

end Sub.S2573s10
