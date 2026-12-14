import Mathlib

set_option autoImplicit false

namespace Audit.A3306s62

def claim_1 : Prop :=
  ∃ (W E : ℕ → ℂ) (ω : ℂ),
    ω = (-1 + Complex.sqrt (-3)) / 2 ∧
    ∀ t : ℂ,
      HasSum (fun n => W n * t ^ n / ((n.factorial : ℕ) : ℂ))
        (3 / (Complex.exp t + Complex.exp (ω * t) + Complex.exp (ω ^ 2 * t))) ∧
      HasSum (fun n => W n * t ^ n / ((n.factorial : ℕ) : ℂ))
        ((∑' l, t ^ (3 * l) / (((3 * l).factorial : ℕ) : ℂ))⁻¹) ∧
      HasSum (fun n => E n * t ^ n / ((n.factorial : ℕ) : ℂ))
        (2 / (Complex.exp t + Complex.exp (-t))) ∧
      HasSum (fun n => E n * t ^ n / ((n.factorial : ℕ) : ℂ))
        ((Complex.cosh t)⁻¹) ∧
      HasSum (fun n => E n * t ^ n / ((n.factorial : ℕ) : ℂ))
        ((∑' l, t ^ (2 * l) / (((2 * l).factorial : ℕ) : ℂ))⁻¹)

end Audit.A3306s62
