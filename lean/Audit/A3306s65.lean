import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s65

noncomputable def claim_1 : Prop := ∀ (r α n : ℕ) (ζ : ℂ) (W : ℕ → ℂ),
    0 < r → 0 < α → IsPrimitiveRoot ζ r →
    (∀ m : ℕ, W m = iteratedDeriv m
      (fun t : ℂ => ((r : ℂ) / ∑ j ∈ Finset.range r, Complex.exp (ζ ^ j * t)) ^ α) 0) →
    W n = ∑ l ∈ Finset.range (n + 1), (Nat.choose (α + l - 1) l : ℂ) *
      iteratedDeriv n
        (fun t : ℂ => (1 - (1 / (r : ℂ)) * ∑ j ∈ Finset.range r, Complex.exp (ζ ^ j * t)) ^ l) 0

end Audit.A3306s65
