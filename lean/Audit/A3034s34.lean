import Mathlib

set_option autoImplicit false

namespace Audit.A3034s34

open MeasureTheory

noncomputable def degenGamma (lam : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (((1 + lam * t) ^ (-(1 / lam) : ℝ) : ℝ) : ℂ) * ((t : ℂ) ^ (s - 1)) ∂MeasureTheory.volume

def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ), 0 < lam → lam < 1 → 0 < s.re → s.re < 1 / lam →
    ((lam : ℂ) ^ s) * degenGamma lam s =
      (∫ t in Set.Ioi (0 : ℝ), (((1 + t) ^ (-(1 / lam) : ℝ) : ℝ) : ℂ) * ((t : ℂ) ^ (s - 1)) ∂MeasureTheory.volume) ∧
    (∫ t in Set.Ioi (0 : ℝ), (((1 + t) ^ (-(1 / lam) : ℝ) : ℝ) : ℂ) * ((t : ℂ) ^ (s - 1)) ∂MeasureTheory.volume) =
      (1 / (2 * Complex.I * Complex.sin ((Real.pi : ℂ) * s))) *
        (∫ z in Set.Iio (0 : ℝ), (((z : ℂ) ^ (s - 1)) / ((1 - (z : ℂ)) ^ (((1 / lam : ℝ) : ℂ)))) ∂MeasureTheory.volume)

end Audit.A3034s34
