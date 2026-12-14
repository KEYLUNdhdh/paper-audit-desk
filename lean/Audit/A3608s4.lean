import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s4

noncomputable def uncodedShufflingRate (q s : ℝ) : ℝ :=
  q * (1 - s / q)

noncomputable def codedShufflingRate (q s n : ℝ) : ℝ :=
  let p := (s - q / n) / (q - q / n)
  q / ((n * p) ^ 2) *
    ((1 - p) ^ (n + 1) + (n - 1) * p * (1 - p) - (1 - p) ^ 2)

def claim_1 : Prop :=
  ∀ q s n : ℝ,
    0 < q →
    0 < n →
    q / n ≤ s →
    s ≤ q →
    s - q / n ≠ 0 →
    let p := (s - q / n) / (q - q / n)
    p ≠ 0 ∧
    codedShufflingRate q s n =
      q / ((n * p) ^ 2) *
        ((1 - p) ^ (n + 1) + (n - 1) * p * (1 - p) - (1 - p) ^ 2) ∧
    codedShufflingRate q s n < uncodedShufflingRate q s

end Audit.A3608s4
