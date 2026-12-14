import Mathlib
import Audit.A3761
import Audit.A3761s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3761s1

theorem solution : Audit.A3761.claim_1 ↔ Audit.A3761s1.claim_1 := by
  constructor
  · intro h lam hlam x hx
    exact h lam x hlam hx
  · intro h p x hp hx
    exact h p hp x hx

end Sub.S3761s1
