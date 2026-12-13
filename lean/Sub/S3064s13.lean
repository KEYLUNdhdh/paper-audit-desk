import Mathlib
import Audit.A3064
import Audit.A3064s13

set_option autoImplicit false

namespace Sub.S3064s13

theorem solution : Audit.A3064.claim_13 ↔ Audit.A3064s13.claim_1 := by
  have hL : ¬ Audit.A3064.claim_13 := Audit.A3064.refute_claim_13
  have hR : ¬ Audit.A3064s13.claim_1 := by
    intro h
    have h1 := (h 1 1).1
    norm_num [Audit.A3064s13.y2, Finset.sum_range_succ] at h1
  exact ⟨fun hh => (hL hh).elim, fun hh => (hR hh).elim⟩

end Sub.S3064s13
