import Mathlib
import Audit.A2565
import Audit.A2565s12

set_option autoImplicit false

namespace Sub.S2565s12

theorem solution : Audit.A2565.claim_12 ↔ Audit.A2565s12.claim_1 := by
  constructor
  · intro _
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;> norm_num [Audit.A2565s12.SumEq] <;> decide
  · intro _
    exact Audit.A2565.prove_claim_12

end Sub.S2565s12
