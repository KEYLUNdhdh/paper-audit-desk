import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3319s9

def claim_1 : Prop := ∀ n : ℕ, 1 ≤ n →
  ⌈(n : ℝ) ^ (1/3 : ℝ) / 2⌉ * ⌈(2 : ℝ) * (n : ℝ) ^ (2/3 : ℝ)⌉ ≥ (n : ℤ)

end Audit.A3319s9
