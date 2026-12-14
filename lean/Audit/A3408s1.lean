import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s1

noncomputable def eChar (α : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (n : ℂ))

noncomputable def shortSum (f : ℤ → ℂ) (α x H : ℝ) : ℂ :=
  ∑' n : ℤ, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H then f n * eChar α n else 0

noncomputable def corrSum (f : ℤ → ℂ) (h : ℤ) : ℂ :=
  ∑' n : ℤ, f n * star (f (n + h))

def claim_1 : Prop :=
  ∀ f : ℤ → ℂ, f.support.Finite → ∀ H : ℝ, 0 < H →
    (∫ α in Set.Icc (0 : ℝ) 1,
      (∫ x : ℝ, ‖shortSum f α x H‖ ^ 2) ^ 2) =
    ∑' h : ℤ, if |(h : ℝ)| ≤ H then (H - |(h : ℝ)|) ^ 2 * ‖corrSum f h‖ ^ 2 else 0

end Audit.A3408s1
