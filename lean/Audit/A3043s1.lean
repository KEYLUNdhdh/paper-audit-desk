import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3043s1

open MeasureTheory

def IsHilbertSchmidtKernelOp (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∃ K : ℝ → ℝ → ℂ,
    MemLp (fun p : ℝ × ℝ => K p.1 p.2) 2 (volume.prod volume) ∧
    ∀ u : Lp ℂ 2 (volume : Measure ℝ),
      ⇑(T u) =ᵐ[volume] fun x => ∫ y, K x y * ⇑u y

def claim_1 : Prop :=
  ∀ f g : ℝ → ℂ,
    MemLp f 2 volume →
    MemLp g 2 volume →
    ∃ hg : ℝ → ℂ,
      MemLp hg 2 volume ∧
      (∀ φ : SchwartzMap ℝ ℂ,
        ∫ x, hg x * φ x =
          ∫ t, g t * ∫ x,
            Complex.exp (2 * Real.pi * Complex.I * ((x * t : ℝ) : ℂ)) * φ x) ∧
      ∃ T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
        IsHilbertSchmidtKernelOp T ∧
        ∀ u : Lp ℂ 2 (volume : Measure ℝ),
          ⇑(T u) =ᵐ[volume] fun x =>
            ∫ y, (f x * hg (x - y)) * ⇑u y

end Audit.A3043s1
