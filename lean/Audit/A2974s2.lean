import Mathlib

set_option autoImplicit false

namespace Audit.A2974s2

def claim_1 : Prop :=
  ∀ (a b c d k : ℝ),
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < k →
    b / a ≥ k ∧ d / c ≥ k →
    (b + d) / (a + c) ≥ k

end Audit.A2974s2
