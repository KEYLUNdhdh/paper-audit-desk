import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s18

def claim_1 : Prop :=
  ∀ (n d e δ : ℕ) (r s x y : ℤ),
    d ∣ n → e ∣ n →
    (Int.natAbs r).gcd d = 1 → (Int.natAbs s).gcd e = 1 →
    ((d.gcd e : ℕ) : ℤ) ∣ r - s →
    δ ∣ n → δ.gcd d = 1 → δ.gcd e = 1 →
    (∃ j : ℤ, ((δ : ℤ) * j ≡ r [ZMOD (d : ℤ)]) ∧ ((δ : ℤ) * j ≡ s [ZMOD (e : ℤ)])) ∧
    (((δ : ℤ) * x ≡ r [ZMOD (d : ℤ)]) → ((δ : ℤ) * x ≡ s [ZMOD (e : ℤ)]) →
     ((δ : ℤ) * y ≡ r [ZMOD (d : ℤ)]) → ((δ : ℤ) * y ≡ s [ZMOD (e : ℤ)]) →
     x ≡ y [ZMOD ((Nat.lcm d e : ℕ) : ℤ)])

end Audit.A3485s18
