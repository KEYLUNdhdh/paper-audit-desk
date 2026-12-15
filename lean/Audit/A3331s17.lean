import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s17

noncomputable def degExpX (lam x t : ℝ) : ℝ := (1 + lam * t) ^ (x / lam)

noncomputable def degLog (lam t : ℝ) : ℝ := (1 / lam) * (t ^ lam - 1)

def claim_1 : Prop :=
  ∀ lam x t : ℝ, lam ≠ 0 →
    degExpX lam x t = (1 + lam * t) ^ (x / lam) ∧
    degExpX lam 1 t = (1 + lam * t) ^ (1 / lam) ∧
    Filter.Tendsto (fun lam' : ℝ => degExpX lam' x t) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (Real.exp (x * t))) ∧
    degLog lam t = (1 / lam) * (t ^ lam - 1) ∧
    t = degLog lam (degExpX lam 1 t) ∧
    t = degExpX lam 1 (degLog lam t)

end Audit.A3331s17
