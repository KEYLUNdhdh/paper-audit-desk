import Mathlib

set_option autoImplicit false

namespace Audit.A2527s4

def fallFact (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fallFact x n * (x - n)

def claim_1 : Prop :=
  ∀ (lam : ℝ), lam ≠ 0 →
  ∀ (T : ℕ → ℕ → ℝ) (S1 : ℕ → ℕ → ℝ) (b : ℕ → ℕ → ℝ) (n k : ℕ),
    (∑ m ∈ Finset.Icc k n, ∑ l ∈ Finset.Icc k m,
      T l k * S1 m l * (Nat.choose n m : ℝ) * fallFact ((k : ℝ) / 2) (n - m))
    =
    (∑ m ∈ Finset.Icc k n,
      S1 m k * b (n - m) k * (Nat.choose n m : ℝ))

end Audit.A2527s4
