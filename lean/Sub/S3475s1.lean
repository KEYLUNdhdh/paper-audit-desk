import Mathlib
import Audit.A3475
import Audit.A3475s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3475s1

theorem solution : Audit.A3475.claim_1 ↔ Audit.A3475s1.claim_1 := by
  constructor
  · intro h m K _ _ _ hcard a b ha
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exfalso
        have h1 : Fintype.card K = 1 := by simpa using hcard
        have h2 : 1 < Fintype.card K := Fintype.one_lt_card
        omega
      · exact hm
    exact h m hm K hcard a b ha
  · intro h m hm F _ _ _ hcard a b ha
    exact h m F hcard a b ha

end Sub.S3475s1
