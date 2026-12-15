import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3892s3

noncomputable def rightLim (f : ℝ → ℝ) : ℝ → ℝ :=
  fun t => sInf ((fun ε => f (t + ε)) '' Set.Ioi 0)

def claim_1 : Prop :=
  ∀ (f : ℝ → ℝ) (R : ℝ),
    Monotone f → 0 < R →
    sSup ((fun t => rightLim f t - R * t) '' Set.Ici 0) =
      sSup ((fun t => f t - R * t) '' Set.Ici 0)

end Audit.A3892s3
