import Mathlib

set_option autoImplicit false

namespace Audit.A2489s6

def IsPrimePower (q : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ ∃ r : ℕ, 0 < r ∧ q = p ^ r

def exp3 (n : ℕ) : ℕ :=
  n.factorization 3

def claim_1 : Prop :=
  ∀ q : ℕ, IsPrimePower q →
    q % 3 ≠ 0 →
    ∀ k : ℕ, 0 < k →
    ∀ m : ℕ, Even m → 0 < m →
      ((∀ y : ZMod (q ^ m),
          (y ^ (2 * k) +
            y ^ k * (y ^ (q ^ (m / 2))) ^ k +
            (y ^ (q ^ (m / 2))) ^ (2 * k) = 0) ↔ y = 0) ↔
        (m % 4 = 0 ∨
          q % 3 = 1 ∨
          (m % 4 = 2 ∧ q % 3 = 2 ∧
            exp3 k ≥ exp3 (q ^ (m / 2) + 1))))

end Audit.A2489s6
