import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2527s4

def fallHalf (x : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (x - (i : ℝ))

def claim_1 : Prop :=
  ∀ (lam : ℝ) (Tlam : ℝ → ℕ → ℕ → ℝ) (S1lam : ℝ → ℕ → ℕ → ℝ)
    (bSecond : ℝ → ℕ → ℕ → ℝ) (n k : ℕ),
    lam ≠ 0 →
    (∑ m ∈ Finset.Icc k n,
      ∑ l ∈ Finset.Icc k m,
        Tlam lam l k * S1lam lam m l * (Nat.choose n m : ℝ) *
          fallHalf ((k : ℝ) / 2) (n - m)) =
    ∑ m ∈ Finset.Icc k n,
      S1lam lam m k * bSecond lam k (n - m) * (Nat.choose n m : ℝ)

end Audit.A2527s4
