import Mathlib
import Audit.A2789
import Audit.A2789s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2789s2

theorem solution : Audit.A2789.claim_2 ↔ Audit.A2789s2.claim_1 := by
  constructor
  · intro h φ hnn hmono hmul
    exact h φ hnn hmono (fun t m ht hm => hmul t ht m (by omega))
  · intro h φ hnn hmono hmul
    exact h φ hnn hmono (fun t ht m hm => hmul t m ht (by omega))

end Sub.S2789s2
