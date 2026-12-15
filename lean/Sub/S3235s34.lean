import Mathlib
import Audit.A3235
import Audit.A3235s34

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s34

theorem solution : Audit.A3235.claim_34 ↔ Audit.A3235s34.claim_1 := by
  constructor
  · intro H
    intro m n x y mu hx hy hmu
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp
      · haveI : NeZero m := ⟨hm.ne'⟩
        haveI : NeZero n := ⟨hn.ne'⟩
        exact H m n mu hmu x y hx hy
  · intro H m n _ _ L hL x y hx hy
    exact H m n x y L hx hy hL

end Sub.S3235s34
