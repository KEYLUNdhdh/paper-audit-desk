import Mathlib
import Audit.A3036
import Audit.A3036s14

set_option autoImplicit false

namespace Sub.S3036s14

theorem solution : Audit.A3036.claim_14 ↔ Audit.A3036s14.claim_1 := by
  constructor
  · intro _
    intro V G hconn
    constructor
    · intro e a b ha hb
      constructor
      · exact Or.inr (Or.inr ⟨a, e, rfl, rfl, ha⟩)
      · exact Or.inr (Or.inr ⟨b, e, rfl, rfl, hb⟩)
    · intro x y
      exact Iff.rfl
  · intro _
    exact Audit.A3036.prove_claim_14

end Sub.S3036s14
