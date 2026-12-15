import Mathlib
import Audit.A2974
import Audit.A2974s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2974s2

theorem solution : Audit.A2974.claim_2 ↔ Audit.A2974s2.claim_1 := by
  constructor
  · intro h a b c d k hpos hge
    obtain ⟨ha, hb, hc, hd, hk⟩ := hpos
    exact h a b c d k ha hb hc hd hk hge.1 hge.2
  · intro h a b c d k ha hb hc hd hk h1 h2
    exact h a b c d k ⟨ha, hb, hc, hd, hk⟩ ⟨h1, h2⟩

end Sub.S2974s2
