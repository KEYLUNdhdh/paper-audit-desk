import Mathlib

set_option autoImplicit false

namespace Audit.A3306s70

def claim_1 : Prop :=
  ∀ (r n α : ℕ) (W : ℕ → ℕ → ℕ → ℂ) (ζ : ℂ),
    0 < r → 0 < α → IsPrimitiveRoot ζ r →
    W r n α =
      ∑ l ∈ Finset.range (n + 1),
        ((α + l - 1).choose l : ℂ) *
          iteratedDeriv n
            (fun t : ℂ =>
              ∑ k ∈ Finset.range (l + 1),
                (l.choose k : ℂ) *
                  (-(1 : ℂ) / r *
                    ∑ j ∈ Finset.range r, Complex.exp (ζ ^ j * t)) ^ k) 0

end Audit.A3306s70
