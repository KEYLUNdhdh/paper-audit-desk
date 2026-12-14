import Mathlib
import Audit.A3394
import Audit.A3394s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3394s2

theorem solution : Audit.A3394.claim_2 ↔ Audit.A3394s2.claim_1 := by
  unfold Audit.A3394.claim_2 Audit.A3394s2.claim_1
  constructor
  · intro h K _ _ _ n m hn hn0 hcard b hb
    have hm : 0 < m := by omega
    have hiff := h m hm K hcard b hb
    simpa only [one_div, Fintype.card_subtype] using hiff
  · intro h m hm F _ _ _ hcard b hb
    have hiff := h F (2 * m) m rfl (by omega) hcard b hb
    simpa only [one_div, Fintype.card_subtype] using hiff

end Sub.S3394s2
