import Mathlib

set_option autoImplicit false

namespace Audit.A3331s34

noncomputable def degExp (lam : ℝ) (x : ℝ) (t : ℝ) : ℂ :=
  ((1 + lam * t : ℝ) : ℂ) ^ (((x / lam : ℝ)) : ℂ)
noncomputable def degGammaInt (lam : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ici (0 : ℝ), ((1 + lam * t : ℝ) : ℂ) ^ (((-1 / lam : ℝ)) : ℂ) * ((t : ℂ) ^ (s - 1))
def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ), 0 < lam → lam < 1 → 0 < s.re → s.re < 1 / lam →
    degGammaInt lam s =
      (∫ t in Set.Ici (0 : ℝ), degExp lam (-1) t * ((t : ℂ) ^ (s - 1))) ∧
    degGammaInt lam s =
      ∫ t in Set.Ici (0 : ℝ), ((1 + lam * t : ℝ) : ℂ) ^ (((-1 / lam : ℝ)) : ℂ) * ((t : ℂ) ^ (s - 1))

end Audit.A3331s34
