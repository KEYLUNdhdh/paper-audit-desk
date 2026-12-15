import Mathlib
import Audit.A3887
import Audit.A3887s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3887s2

theorem solution : Audit.A3887.claim_2 ↔ Audit.A3887s2.claim_1 := by
  constructor
  · intro h a b c ha hb _ hmax hsum
    exact h a b c ha hb hmax hsum
  · intro h a b c ha hb hmax hsum
    have hc : 1 ≤ c := le_trans ha (le_trans (le_max_left a b) hmax)
    exact h a b c ha hb hc hmax hsum

end Sub.S3887s2
