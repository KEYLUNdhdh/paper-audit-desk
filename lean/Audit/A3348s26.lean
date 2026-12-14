import Mathlib

set_option autoImplicit false

namespace Audit.A3348s26

def claim_1 : Prop :=
  ∀ p a k : ℕ, Nat.Prime p → 0 < a → 0 < k →
    (Finset.sum (Finset.range (k + 1)) (fun j => -(-1 : ℤ) ^ (j / p) * (Nat.choose a (j / p) : ℤ))
      = -(p : ℤ) * (-1 : ℤ) ^ (k / p) * (Nat.choose (a - 1) (k / p) : ℤ)
        + ((p : ℤ) - 1 - (k % p : ℤ)) * (-1 : ℤ) ^ (k / p) * (Nat.choose a (k / p) : ℤ)
    ∧ Finset.sum (Finset.range (k + 1)) (fun j => -(-1 : ℤ) ^ (j / p) * (Nat.choose a (j / p) : ℤ))
      ≤ (p : ℤ) * (Nat.choose a (k / p) : ℤ))

end Audit.A3348s26
