import Mathlib
import Audit.A3036
import Audit.A3036s15

set_option autoImplicit false

namespace Sub.S3036s15

theorem solution : Audit.A3036.claim_15 ↔ Audit.A3036s15.claim_1 := by
  constructor
  · intro _ V G _ n hn
    cases n with
    | zero => omega
    | succ m =>
      simp [Audit.A3036s15.vertexCount, Audit.A3036s15.edgeCount, Audit.A3036s15.triCounts]
  · intro _
    exact Audit.A3036.prove_claim_15

end Sub.S3036s15
