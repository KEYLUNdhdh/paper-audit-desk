import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s15

def claim_1 : Prop :=
  ∀ (n d e : ℕ) (r s : ℤ),
    0 < n → 0 < d → 0 < e → d ∣ n → e ∣ n →
    Int.gcd r d = 1 → Int.gcd s e = 1 →
    ((Nat.gcd d e : ℤ) ∣ r - s) →
    ((n : ℚ) / (Nat.lcm d e : ℚ)) *
      (∑ δ ∈ Finset.filter (fun δ => Nat.Coprime δ (d * e)) (Nat.divisors n),
        ((ArithmeticFunction.moebius δ : ℤ) : ℚ) / (δ : ℚ)) =
      ((n : ℚ) / (Nat.lcm d e : ℚ)) *
        (((Nat.totient n : ℚ) / (n : ℚ)) /
          ((Nat.totient (d * e) : ℚ) / ((d * e) : ℚ))) ∧
    ((n : ℚ) / (Nat.lcm d e : ℚ)) *
        (((Nat.totient n : ℚ) / (n : ℚ)) /
          ((Nat.totient (d * e) : ℚ) / ((d * e) : ℚ))) =
      ((Nat.totient n : ℚ) / (Nat.totient (d * e) : ℚ)) * (Nat.gcd d e : ℚ)

end Audit.A3485s15
