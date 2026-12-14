import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s9

noncomputable def fccIntegrand (k1 k2 k3 : ℝ) : ℝ :=
  (1 - (1 / 3) * (Real.cos k1 * Real.cos k2 + Real.cos k2 * Real.cos k3 + Real.cos k1 * Real.cos k3))⁻¹
def claim_1 : Prop :=
  (1 / (2 * Real.pi) ^ 3) * (∫ k1 in (-Real.pi)..Real.pi, ∫ k2 in (-Real.pi)..Real.pi, ∫ k3 in (-Real.pi)..Real.pi, fccIntegrand k1 k2 k3) = (9 / (4 * Real.pi ^ 3)) * (Real.Gamma (1 / 3)) ^ 6

end Audit.A3420s9
