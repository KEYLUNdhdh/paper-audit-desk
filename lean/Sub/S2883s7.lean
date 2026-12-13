import Mathlib
import Audit.A2883
import Audit.A2883s7

set_option autoImplicit false

namespace Sub.S2883s7

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A2883.claim_7 ↔ Audit.A2883s7.claim_1 := by
  classical
  constructor
  · intro h r hr
    simpa [Audit.A2883.BlockIndex, Audit.A2883s7.BlockIdx,
      Fintype.card_sigma, Fintype.card_prod, Nat.choose_two_right] using h r hr
  · intro h r hr
    simpa [Audit.A2883.BlockIndex, Audit.A2883s7.BlockIdx,
      Fintype.card_sigma, Fintype.card_prod, Nat.choose_two_right] using h r hr

end Sub.S2883s7
