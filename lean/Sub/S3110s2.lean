import Mathlib
import Audit.A3110
import Audit.A3110s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3110s2

theorem solution : Audit.A3110.claim_2 ↔ Audit.A3110s2.claim_1 := by
  constructor
  · intro h H K _ _ _ _ hcop
    apply h H K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact hcop
  · intro h H K _ _ _ _ hcop
    haveI := Fintype.ofFinite H
    haveI := Fintype.ofFinite K
    apply h H K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcop
    exact hcop

end Sub.S3110s2
