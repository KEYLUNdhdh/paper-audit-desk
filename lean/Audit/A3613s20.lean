import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s20

def claim_1 : Prop :=
  ∃ e : ℕ → ℝ,
    Filter.Tendsto e Filter.atTop (nhds 0) ∧
    ∀ N : ℕ,
      ∀ d : ℕ,
        1 ≤ d →
        (((2 : ℝ) ^ (d + 1) - 1) ^ ((N : ℝ) / (2 * (d : ℝ)))) =
          (2 : ℝ) ^ ((N : ℝ) / 2 * (1 + 1 / (d : ℝ) -
            (1 + e d) / ((2 * Real.log 2) * (d : ℝ) * (2 : ℝ) ^ d)))

end Audit.A3613s20
