import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s9

def claim_1 : Prop :=
  ∀ (n d : ℕ) (χ : DirichletCharacter ℂ n),
    0 < n → d ∣ n → χ.conductor = d →
    ∑ a ∈ Finset.Icc 1 n, (Nat.gcd (a - 1) n : ℂ) * χ a =
      (Nat.totient n : ℂ) * ∑ e ∈ Nat.divisors (n / d), (1 : ℂ)

end Audit.A3485s9
