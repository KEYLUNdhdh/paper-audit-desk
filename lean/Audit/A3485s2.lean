import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s2

def claim_1 : Prop :=
  ∀ (n d e : ℕ) (r s : ℤ), d ∣ n → e ∣ n →
    (∑ a ∈ ((Finset.Icc 1 n).filter (fun a => Nat.Coprime a n ∧
      (a : ℤ) ≡ r [ZMOD (d : ℤ)] ∧ (a : ℤ) ≡ s [ZMOD (e : ℤ)])), (1 : ℚ)) =
      if Nat.Coprime r.natAbs d ∧ Nat.Coprime s.natAbs e ∧
          ((Nat.gcd d e : ℤ) ∣ r - s) then
        (Nat.totient n : ℚ) / (Nat.totient (d * e) : ℚ) * (Nat.gcd d e : ℚ)
      else 0

end Audit.A3485s2
