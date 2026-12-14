import Mathlib

set_option autoImplicit false

namespace Audit.A3330s13

def claim_1 : Prop :=
  ∀ (k : ℕ) (b q : ℝ),
    0 < b → 0 < q → q < 1 →
    Real.exp b * q ^ k ≤ 2 * b →
    (k : ℝ) > (Real.log (2 * b) - b) / Real.log q

end Audit.A3330s13
