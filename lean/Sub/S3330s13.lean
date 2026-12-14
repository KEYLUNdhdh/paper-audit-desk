import Mathlib
import Audit.A3330
import Audit.A3330s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3330s13

theorem solution : Audit.A3330.claim_13 ↔ Audit.A3330s13.claim_1 := by
  constructor
  · intro h
    intro k b q hb hq0 hq1 hcond
    exact h b q k hb hq0 hq1 hcond
  · intro h
    intro b q k hb hq0 hq1 hcond
    exact h k b q hb hq0 hq1 hcond

end Sub.S3330s13
