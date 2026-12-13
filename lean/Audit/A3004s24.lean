import Mathlib

set_option autoImplicit false

namespace Audit.A3004s24

def OverlineMagog (k : ℕ) (n : ℤ) (a : ℕ → ℤ) : Prop :=
  1 ≤ k ∧ (k : ℤ) ≤ n ∧ -1 ≤ n - a 0 ∧
  (∀ p : ℕ, p + 1 < k → -1 ≤ a p - a (p + 1)) ∧ 0 ≤ a (k - 1)
def claim_1 : Prop :=
  ∃ B : ℕ → ℤ → (ℕ → ℤ) → ℤ, ∀ k : ℕ, 1 ≤ k →
    (∀ n : ℤ, ∀ a : ℕ → ℤ, (k : ℤ) < n →
      (∀ p : ℕ, p + 1 < k → a (p + 1) ≤ a p) →
      (∀ p : ℕ, p < k → 1 ≤ a p) → (k : ℤ) ≤ a 0 →
      (∑ s ∈ (Finset.range k).powerset,
        (-1 : ℤ) ^ s.card *
          B k n (fun j => a j - (if j ∈ s then 1 else 0))) = B k (n - 1) a) ∧
    (∀ n : ℤ, ∀ a : ℕ → ℤ, OverlineMagog k n a →
      ∀ i : ℕ, i + 1 < k → a i - a (i + 1) = -1 → B k n a = 0) ∧
    (∀ n : ℤ, ∀ a : ℕ → ℤ, OverlineMagog k n a →
      a (k - 1) = 0 → B k n a = 0) ∧
    (∀ n : ℤ, ∀ a : ℕ → ℤ, OverlineMagog k n a →
      B k n (Function.update a 0 (n + 1)) = 0) ∧
    (∀ a : ℕ → ℤ, OverlineMagog k (k : ℤ) a →
      B k (k : ℤ) a = B (k - 1) (k : ℤ) a *
        (if a (k - 1) = 1 then (1 : ℤ) else 0)) ∧
    (∀ a : ℕ → ℤ, OverlineMagog 1 1 a →
      B 1 1 a = (if a 0 = 1 then (1 : ℤ) else 0))

end Audit.A3004s24
