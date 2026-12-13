import Mathlib

set_option autoImplicit false

namespace Audit.A2489s7

def exp3 (i : ℕ) : ℕ :=
  i.factorization 3

def claim_1 : Prop :=
  ∀ (k q m : ℕ), 0 < k →
    IsPrimePow q →
    q % 3 ≠ 0 →
    Even m →
    0 < m →
    ∀ (K : Type*) [Field K] [Fintype K], Fintype.card K = q ^ m →
      (Function.Bijective (fun x : K => x + x ^ (k * q ^ (m / 2) - (k - 1)) + x ^ ((k + 1) - k * q ^ (m / 2)))
        ↔
      (m % 4 = 0 ∨
        q % 3 = 1 ∨
        (m % 4 = 2 ∧ q % 3 = 2 ∧ exp3 k ≥ exp3 (q ^ (m / 2) + 1))))

end Audit.A2489s7
