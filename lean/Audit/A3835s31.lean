import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s31

def claim_1 : Prop := ∀ (n k : ℝ), n ≥ 4 → k ≥ 1 → k ≤ n - 2 →
  (n * k - 1) / n + 1 / (n * (k + 3)) = k - (k + 1) / (n * (k + 2))

end Audit.A3835s31
