import Mathlib

set_option autoImplicit false

namespace Audit.A3306s64

def complexPow (z : ℂ) : Nat → ℂ
  | 0 => 1
  | n + 1 => z * complexPow z n

def claim_1 : Prop :=
  ∀ alpha : Nat, 0 < alpha →
    ∀ w : ℂ, ‖w‖ < 1 →
      HasSum (fun l : Nat =>
        (Nat.choose (alpha + l - 1) l : ℂ) * complexPow (-w) l)
        ((1 + w) ^ (-(alpha : ℤ)))

end Audit.A3306s64
