import Mathlib

set_option autoImplicit false

namespace Audit.A3306s3

def Congruent (a b m : ℤ) : Prop :=
  a % m = b % m

def claim_1 : Prop :=
  ∀ (E : ℕ → ℤ) (k : ℕ) (n m : ℕ),
    1 ≤ k →
      (Congruent (E (2 * n)) (E (2 * m)) (2 ^ k) ↔
        Congruent (2 * n : ℤ) (2 * m : ℤ) (2 ^ k))

end Audit.A3306s3
