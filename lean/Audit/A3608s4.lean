import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s4

def claim_1 : Prop :=
  ∀ (n : ℕ) (q s : ℝ),
    0 < (n : ℝ) → (n : ℝ) ≠ 1 → 0 < q → q / (n : ℝ) ≤ s → s ≤ q →
    let p : ℝ := (s - q / (n : ℝ)) / (q - q / (n : ℝ));
    p ≠ 0 →
    let R_c : ℝ := q / ((n : ℝ) * p) ^ 2 * ((1 - p) ^ (n + 1) + ((n : ℝ) - 1) * p * (1 - p) - (1 - p) ^ 2);
    R_c < q * (1 - s / q)

end Audit.A3608s4
