import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s9

noncomputable def betaCount (K : Type*) [Field K] [Fintype K] (k q : ℕ) (a b : K) : ℕ :=
  Nat.card { xy : K × K // xy.1 ^ (k * (q - 1)) - xy.2 ^ (k * (q - 1)) = b ∧ (xy.1 + a) ^ (k * (q - 1)) - (xy.2 + a) ^ (k * (q - 1)) = b }

noncomputable def nuCount (K : Type*) [Field K] [Fintype K] (k q i : ℕ) : ℕ :=
  Nat.card { b : K // b ≠ 0 ∧ betaCount K k q 1 b = i }

def claim_1 : Prop :=
  ∀ (p m k : ℕ) (K : Type*) [Field K] [Fintype K],
    Nat.Prime p →
    Odd p →
    0 < m →
    0 < k →
    Nat.gcd k (p ^ m + 1) = 1 →
    Fintype.card K = (p ^ m) ^ 2 →
    CharP K p →
    ((p ^ m) % 3 = 2 →
      (∀ b : K, b ≠ 0 → betaCount K k (p ^ m) 1 b = 0 ∨ betaCount K k (p ^ m) 1 b = 2) ∧
      ((nuCount K k (p ^ m) 0 : ℤ) = (((p ^ m : ℕ) : ℤ) ^ 2 - 1) / 2 + 2 * (((p ^ m : ℕ) : ℤ)) - 6) ∧
      ((nuCount K k (p ^ m) 2 : ℤ) = (((p ^ m : ℕ) : ℤ) ^ 2 - 1) / 2 - 2 * (((p ^ m : ℕ) : ℤ)) + 6)) ∧
    (¬ (p ^ m) % 3 = 2 →
      (∀ b : K, b ≠ 0 → betaCount K k (p ^ m) 1 b = 0 ∨ betaCount K k (p ^ m) 1 b = 2) ∧
      ((nuCount K k (p ^ m) 0 : ℤ) = (((p ^ m : ℕ) : ℤ) ^ 2 - 1) / 2 + 2 * ((((p ^ m : ℕ) : ℤ)) - 1)) ∧
      ((nuCount K k (p ^ m) 2 : ℤ) = (((p ^ m : ℕ) : ℤ) ^ 2 - 1) / 2 - 2 * ((((p ^ m : ℕ) : ℤ)) - 1)))

end Audit.A3394s9
