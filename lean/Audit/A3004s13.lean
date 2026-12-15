import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s13

open Finset
def magogBar (k : ℕ) (n : ℤ) (a : ℕ → ℤ) : Prop :=
  1 ≤ k ∧ (k : ℤ) ≤ n ∧ -1 ≤ n - a 0 ∧
    (∀ i : ℕ, i + 1 < k → -1 ≤ a i - a (i + 1)) ∧ 0 ≤ a (k - 1)
def monoPos (k : ℕ) (n : ℤ) (a : ℕ → ℤ) : Prop :=
  a 0 ≤ n ∧ (∀ i : ℕ, i < k → 1 ≤ a i) ∧
    ∀ i : ℕ, i + 1 < k → a (i + 1) ≤ a i
def pdeMagog (X : ℕ → ℤ → (ℕ → ℤ) → ℤ) : Prop :=
  ∀ (k : ℕ) (n : ℤ) (a : ℕ → ℤ), n > (k : ℤ) → monoPos k n a →
    (∑ s ∈ (Finset.range k).powerset,
      (-1 : ℤ) ^ s.card * X k n (fun i => a i - if i ∈ s then 1 else 0)) =
      X k (n - 1) a
def boundsMagog (X : ℕ → ℤ → (ℕ → ℤ) → ℤ) : Prop :=
  (∀ (k : ℕ) (n : ℤ) (a : ℕ → ℤ) (i : ℕ), magogBar k n a → i + 1 < k →
      a i - a (i + 1) = -1 → X k n a = 0) ∧
  (∀ (k : ℕ) (n : ℤ) (a : ℕ → ℤ), magogBar k n a → a (k - 1) = 0 →
      X k n a = 0) ∧
  (∀ (k : ℕ) (n : ℤ) (a : ℕ → ℤ), magogBar k n (Function.update a 0 (n + 1)) →
      X k n (Function.update a 0 (n + 1)) = 0) ∧
  (∀ (k : ℕ) (a : ℕ → ℤ), X k (k : ℤ) a =
      X (k - 1) (k : ℤ) a * (if a (k - 1) = 1 then 1 else 0)) ∧
  (∀ a : ℕ → ℤ, magogBar 1 1 a → X 1 1 a = if a 0 = 1 then 1 else 0)
def claim_1 : Prop :=
  ∃! X : ℕ → ℤ → (ℕ → ℤ) → ℤ, pdeMagog X ∧ boundsMagog X

end Audit.A3004s13
