import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s16

def claim_1 : Prop :=
  ∀ (n e : ℕ) (w : ℤ) (lam : ℤ → ℂ),
    e ∣ n →
    (∀ b : ℤ, lam b = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (b : ℂ) / (n : ℂ))) →
    (∑ b ∈ (Finset.Icc 1 n).filter (fun b => e ∣ b), lam (b : ℤ)) =
      (∑ c ∈ Finset.Icc 1 (n / e),
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (c : ℂ) / ((n / e : ℕ) : ℂ))) ∧
    (∑ c ∈ Finset.Icc 1 (n / e),
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (c : ℂ) / ((n / e : ℕ) : ℂ))) =
      if (((n / e : ℕ) : ℤ) ∣ w) then ((n / e : ℕ) : ℂ) else 0

end Audit.A3485s16
