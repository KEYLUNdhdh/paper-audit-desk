import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s14

def claim_1 : Prop := ∀ (n d e : ℕ) (r s : ℤ) (δ : ℕ), d ∣ n → e ∣ n →
  Nat.gcd (Int.natAbs r) d = 1 → Nat.gcd (Int.natAbs s) e = 1 →
  ((Nat.gcd d e : ℤ) ∣ r - s) → δ ∣ n → Nat.gcd δ d = 1 → Nat.gcd δ e = 1 →
  (((Finset.Icc 1 (n / δ)).filter (fun j : ℕ => (((δ : ℤ) * (j : ℤ)) ≡ r [ZMOD (d : ℤ)]) ∧ (((δ : ℤ) * (j : ℤ)) ≡ s [ZMOD (e : ℤ)]))).card : ℚ) =
  (n : ℚ) / ((δ : ℚ) * ((Nat.lcm d e : ℕ) : ℚ))

end Audit.A3485s14
