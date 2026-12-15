import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s11

def gcdAll {k : ℕ} (a n : ℕ) (b : Fin k → ℕ) : ℕ :=
  ((List.ofFn b).append [n]).foldl Nat.gcd (a - 1)

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (χ : DirichletCharacter ℂ n) (k : ℕ),
    0 < χ.conductor → χ.conductor ∣ n →
    (∑ a ∈ Finset.Icc (1 : ℕ) n,
      ∑ b : Fin k → Fin n,
        (gcdAll a n (fun ℓ => (b ℓ).val + 1) : ℂ) * χ (a : ZMod n) *
          ∏ ℓ : Fin k, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (0 : ℂ) * ((b ℓ).val + 1 : ℂ) / (n : ℂ)))
    =
    (Nat.totient n : ℂ) *
      ∑ e ∈ Nat.divisors (n / χ.conductor), (e : ℂ) ^ k

end Audit.A3485s11
