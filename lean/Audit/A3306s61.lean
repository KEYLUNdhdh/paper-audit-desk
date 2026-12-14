import Mathlib

set_option autoImplicit false

namespace Audit.A3306s61

def claim_1 : Prop :=
  ∀ (r α : ℕ) (ζ : ℂ), 0 < r → 0 < α → IsPrimitiveRoot ζ r →
    ∃ W : ℕ → ℂ, ∀ t : ℂ,
      HasSum (fun n => W n * t ^ n / ((n.factorial : ℕ) : ℂ))
        (((r : ℂ) / (∑ j ∈ Finset.range r, Complex.exp (ζ ^ j * t))) ^ α) ∧
      HasSum (fun n => W n * t ^ n / ((n.factorial : ℕ) : ℂ))
        ((∑' l, t ^ (r * l) / (((r * l).factorial : ℕ) : ℂ)) ^ (-(α : ℤ)))

end Audit.A3306s61
