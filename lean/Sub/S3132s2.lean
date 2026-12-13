import Mathlib
import Audit.A3132
import Audit.A3132s2

set_option autoImplicit false

namespace Sub.S3132s2

theorem solution : Audit.A3132.claim_2 ↔ Audit.A3132s2.claim_1 := by
  constructor
  · intro h G X _ _ _ _
    have hh := h G X
    have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
    rw [hG]
    exact hh
  · intro h G X _ _ _ _
    have hh := h G X
    have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
    rw [← hG]
    exact hh

end Sub.S3132s2
