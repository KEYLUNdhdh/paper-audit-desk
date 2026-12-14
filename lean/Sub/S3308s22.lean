import Mathlib
import Audit.A3308
import Audit.A3308s22

set_option autoImplicit false

namespace Sub.S3308s22

theorem solution : Audit.A3308.claim_22 ↔ Audit.A3308s22.claim_1 := by
  constructor
  · intro h m n x y mu x_pos y_pos mu_pos
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      dsimp only
      simp
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        dsimp only
        simp
      · haveI : NeZero m := ⟨Nat.ne_of_gt hm⟩
        haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
        exact h m n mu mu_pos x y x_pos y_pos
  · intro h m n _ _ L hL x y hx hy
    exact h m n x y L hx hy hL

end Sub.S3308s22
