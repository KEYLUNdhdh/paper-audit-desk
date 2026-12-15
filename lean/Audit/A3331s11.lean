import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s11

noncomputable def degGamma (lam : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.ofReal ((1 + lam * t) ^ (-1 / lam)) * (t : ℂ) ^ (s - 1)
def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ), 0 < lam → lam < 1 → 0 < s.re → s.re < (1 - lam) / lam →
    degGamma lam (s + 1) = s / (1 - (lam : ℂ)) ^ (s + 1) * degGamma (lam / (1 - lam)) s

end Audit.A3331s11
