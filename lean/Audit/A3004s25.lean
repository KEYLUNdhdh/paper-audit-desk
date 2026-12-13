import Mathlib

set_option autoImplicit false

namespace Audit.A3004s25

def OverlineGog (k : ℕ) (n : ℤ) (a : ℕ → ℤ) : Prop :=
  (k : ℤ) ≤ n ∧ -1 ≤ n - a 0 ∧
  (∀ p : ℕ, p + 1 < k → a (p + 1) ≤ a p) ∧
  (∀ p : ℕ, p < k → (k : ℤ) - 1 - (p : ℤ) ≤ a p) ∧
  (a 0 = n + 1 → (∀ p : ℕ, p + 1 < k → a (p + 1) ≤ 0 ∨ a 1 ≤ n)) ∧
  (n = (k : ℤ) → a 0 = (k : ℤ) → ∀ p : ℕ, p + 1 < k → p = 0 → a 1 < (k : ℤ))
def LandGog (k : ℕ) (n : ℤ) (a : ℕ → ℤ) : Prop :=
  (k : ℤ) ≤ n ∧ (k : ℤ) ≤ a 0 ∧ (1 : ℤ) ≤ a (k - 1) ∧
  (∀ p : ℕ, p + 1 < k → a (p + 1) ≤ a p) ∧
  (∀ p : ℕ, p < k → (k : ℤ) - (p : ℤ) ≤ a p) ∧ a 0 ≤ n ∧
  (∀ p : ℕ, p < k → 1 ≤ a p)
def NextA (k : ℕ) (a : ℕ → ℤ) (p : ℕ) : ℤ :=
  if p + 1 < k then a (p + 1) else 0
def claim_1 : Prop :=
  ∃ Mt : ℕ → ℤ → (ℕ → ℤ) → ℤ, ∀ k : ℕ, 1 ≤ k →
    (∀ n : ℤ, ∀ a : ℕ → ℤ, (k : ℤ) < n → LandGog k n a →
      (∑ s ∈ (Finset.filter (fun p => 0 < a p - NextA k a p) (Finset.range k)).powerset,
        (-1 : ℤ) ^ s.card *
          Mt k n (fun j => a j - (if j ∈ s then 1 else 0))) =
        Mt k (n - 1) (fun j => if j = 0 then a 0 else min (a (j - 1) - 1) (a j))) ∧
    (∀ n : ℤ, ∀ a : ℕ → ℤ, OverlineGog k n a →
      ∀ i : ℕ, i < k → a i = (k : ℤ) - ((i : ℤ) + 1) → Mt k n a = 0) ∧
    (∀ n : ℤ, ∀ a : ℕ → ℤ, OverlineGog k n a →
      Mt k n (Function.update a 0 (n + 1)) = 0) ∧
    (∀ a : ℕ → ℤ, OverlineGog k (k : ℤ) a → a 0 = (k : ℤ) →
      Mt k (k : ℤ) a = Mt (k - 1) (k : ℤ) (fun p => a (p + 1))) ∧
    (Mt 1 1 (fun p => if p = 0 then (1 : ℤ) else 0) = 1)

end Audit.A3004s25
