import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s8

def claim_1 : Prop :=
  (1 / (2 * Real.pi) ^ 3) *
    (∫ k1 in (-Real.pi)..Real.pi,
      ∫ k2 in (-Real.pi)..Real.pi,
        ∫ k3 in (-Real.pi)..Real.pi,
          1 / (1 - Real.cos k1 * Real.cos k2 * Real.cos k3)) =
    1 / ((2 : ℝ) ^ ((14 : ℝ) / 3) * Real.pi ^ 4) * (Real.Gamma (1 / 4)) ^ 4

end Audit.A3420s8
