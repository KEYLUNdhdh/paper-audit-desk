import Mathlib
import Audit.A2686
import Audit.A2686s12

set_option autoImplicit false

namespace Sub.S2686s12

theorem solution : Audit.A2686.claim_12 ↔ Audit.A2686s12.claim_1 := by
  constructor
  · intro h t _ht
    exact h t
  · intro h t
    cases t with
    | zero => simp
    | succ n => exact h (n + 1) (Nat.succ_pos n)

end Sub.S2686s12
