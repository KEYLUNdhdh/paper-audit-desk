import Mathlib
import Audit.A2908
import Audit.A2908s13

set_option autoImplicit false

namespace Sub.S2908s13

theorem solution : Audit.A2908.claim_13 ↔ Audit.A2908s13.claim_1 := by
  have hL : ¬ Audit.A2908.claim_13 := Audit.A2908.refute_claim_13
  have hR : ¬ Audit.A2908s13.claim_1 := by
    intro h
    have h1 := (h 1 1).1
    norm_num [Audit.A2908s13.y2, Finset.sum_range_succ] at h1
  exact ⟨fun hh => (hL hh).elim, fun hh => (hR hh).elim⟩

end Sub.S2908s13
