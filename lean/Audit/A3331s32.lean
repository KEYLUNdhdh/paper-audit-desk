import Mathlib

set_option autoImplicit false

namespace Audit.A3331s32

noncomputable def degGammaInt (lam : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ici (0 : ℝ), ((1 + lam * t : ℝ) : ℂ) ^ (((-1 / lam : ℝ)) : ℂ) * ((t : ℂ) ^ (s - 1))
noncomputable def hankelPos (lam : ℝ) (s : ℂ) : ℂ :=
  - ∫ x in Set.Ici (0 : ℝ), ((-(x : ℂ)) ^ (s - 1) / (1 + (x : ℂ)) ^ (((1 / lam : ℝ)) : ℂ))
def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ), 0 < lam → lam < 1 → 0 < s.re → s.re < 1 / lam →
    Complex.sin (Real.pi * s) ≠ 0 →
    (lam : ℂ) ^ s * degGammaInt lam s =
      Complex.I / (2 * Complex.sin (Real.pi * s)) * hankelPos lam s

end Audit.A3331s32
