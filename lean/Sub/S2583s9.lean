import Mathlib
import Audit.A2583
import Audit.A2583s9

set_option autoImplicit false

namespace Sub.S2583s9

theorem solution : Audit.A2583.claim_9 ↔ Audit.A2583s9.claim_1 := by
  constructor
  · intro _
    intro K _ _ m n M hm hn a ha
    have h := Audit.A2583.prove_claim_9 K m n a hm hn
    rw [ha] at h
    exact h
  · intro _
    exact Audit.A2583.prove_claim_9

end Sub.S2583s9
