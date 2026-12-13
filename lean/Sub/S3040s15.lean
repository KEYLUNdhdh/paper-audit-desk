import Mathlib
import Audit.A3040
import Audit.A3040s15

set_option autoImplicit false

namespace Sub.S3040s15

theorem solution : Audit.A3040.claim_15 ↔ Audit.A3040s15.claim_1 := by
  constructor
  · intro h n τ₁ τ₂ τ₃ hprod
    let t : Audit.A3040.TripleOne n := ⟨(τ₁, τ₂, τ₃), hprod⟩
    obtain ⟨h1, h2, h3⟩ := h n t
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · exact congrArg Subtype.val h1
    · exact congrArg Subtype.val h2
    · exact congrArg Subtype.val h3
  · intro h n t
    obtain ⟨h1, h2, h3, h4, h5⟩ := h n t.1.1 t.1.2.1 t.1.2.2 t.2
    refine ⟨?_, ?_, ?_⟩
    · apply Subtype.ext
      exact h3
    · apply Subtype.ext
      exact h4
    · apply Subtype.ext
      exact h5

end Sub.S3040s15
