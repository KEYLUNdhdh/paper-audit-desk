import Mathlib

set_option autoImplicit false

namespace Audit.A2686s11

def claim_1 : Prop :=
  ∀ (N k : ℕ), 0 < k → k ≤ N →
    (N.choose k : ℝ) ≥ ((N : ℝ) / k) ^ k

end Audit.A2686s11
