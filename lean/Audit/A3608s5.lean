import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s5

noncomputable def uncodedShufflingRate (q s : ℝ) : ℝ :=
  q * (1 - s / q)

noncomputable def codedShufflingRateLimit (q s n : ℝ) : ℝ :=
  q * (1 - s / q) / (1 + n * s / q)

def claim_1 : Prop :=
  ∀ q n : ℝ,
    0 < q →
    0 < n →
    ∀ s : ℝ,
      s = q / n →
      codedShufflingRateLimit q s n = (1 / 2) * uncodedShufflingRate q s

end Audit.A3608s5
