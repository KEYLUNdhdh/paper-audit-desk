import Mathlib
import Audit.A2697
import Audit.A2697s10

set_option autoImplicit false

namespace Sub.S2697s10

theorem solution : Audit.A2697.claim_10 ↔ Audit.A2697s10.claim_1 := by
  constructor
  · intro h p m hp N
    exact h p (m + 1) hp N
  · intro h p n hp N
    cases n with
    | zero =>
      ext i j
      exact Fin.elim0 i
    | succ m =>
      exact h p m hp N

end Sub.S2697s10
