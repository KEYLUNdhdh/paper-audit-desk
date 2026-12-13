import Mathlib

set_option autoImplicit false

namespace Audit.A3043s1

def hilbertSchmidtOp (T : (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) →L[ℂ] (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))) : Prop :=
  ∀ b : ℕ → MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ), Orthonormal ℂ b → Summable fun n => ‖T (b n)‖ ^ 2

noncomputable def fgApply (f g ψ : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) : ℝ → ℂ :=
  fun x => f x * ∫ z : ℝ, (∫ y : ℝ, g y * Complex.exp (2 * Real.pi * Complex.I * (z - x) * y)) * ψ z

def claim_1 : Prop :=
  ∀ f g : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ),
    ∃ T : (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) →L[ℂ] (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)),
      hilbertSchmidtOp T ∧ ∀ ψ : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ), ⇑(T ψ) =ᵐ[MeasureTheory.volume] fgApply f g ψ

end Audit.A3043s1
