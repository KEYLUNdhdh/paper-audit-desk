import Mathlib
import Audit.A3506
import Audit.A3506s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s15

theorem solution : Audit.A3506.claim_15 ↔ Audit.A3506s15.claim_1 := by
  constructor
  · intro h ε k h0 h1 hk
    subst hk
    exact (h ε h0 h1).2
  · intro h ε h0 h1
    exact ⟨Nat.le_ceil _, h ε (Nat.ceil (2 / ε)) h0 h1 rfl⟩

end Sub.S3506s15
