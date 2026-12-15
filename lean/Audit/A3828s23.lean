import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s23

structure GaussianChannelParameters where
  noise : ℝ
  attenuation : ℝ
  signalEnergy : ℝ
  entanglementCapacity : ℝ

def claim_1 : Prop :=
  ∀ p : GaussianChannelParameters,
    0 < p.noise ∧
    0 < p.attenuation ∧
    0 < p.signalEnergy ∧
    p.attenuation ≤ 1 ∧
    Real.logb 2 (1 + p.signalEnergy / (p.noise / p.attenuation ^ 2 + 1)) ≤
      p.entanglementCapacity ∧
    p.entanglementCapacity ≤
      Real.logb 2 (1 + p.attenuation ^ 2 * (p.signalEnergy + 1) / (p.noise - 1))

end Audit.A3828s23
