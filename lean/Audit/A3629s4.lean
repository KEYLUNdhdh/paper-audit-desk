import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s4

def PathIn (A : ℕ → ℕ → ℝ) (S : ℕ → Prop) (i j : ℕ) : Prop :=
  S i ∧ Relation.ReflTransGen (fun a b : ℕ => S a ∧ A a b ≠ 0) i j

def claim_1 : Prop :=
  ∀ (n a : ℕ), 2 ≤ a → a < n →
  ∀ (A Ared Ahat : ℕ → ℕ → ℝ),
    (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → 0 ≤ A i j ∧ A i j = A j i) →
    (∀ i j : ℕ, 1 ≤ i → i ≤ a → 1 ≤ j → j ≤ a → 0 ≤ Ared i j ∧ Ared i j = Ared j i) →
    (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → Ahat i j = A i j) →
    (∀ i : ℕ, 1 ≤ i → i ≤ n → (0 < Ahat i (n + 1) ↔ 0 < A i i)) →
    ((∀ i j : ℕ, 1 ≤ i → i ≤ a → 1 ≤ j → j ≤ a →
        (0 < Ared i j ↔
          PathIn A (fun z => z = i ∨ z = j ∨ (a < z ∧ z ≤ n)) i j)) ∧
     (∀ i : ℕ, 1 ≤ i → i ≤ a →
        ((0 < Ared i i ↔
          PathIn Ahat (fun z => z = i ∨ (a < z ∧ z ≤ n)) i (n + 1)) ∧
         (0 < Ared i i ↔
          (0 < A i i ∨ ∃ j : ℕ, a < j ∧ j ≤ n ∧ 0 < A j j ∧
            PathIn A (fun z => z = i ∨ z = j ∨ (a < z ∧ z ≤ n)) i j)))) ∧
     (∀ (β : Finset ℕ),
        (∀ x : ℕ, x ∈ β → a < x ∧ x ≤ n) →
        (∀ x y : ℕ, x ∈ β → y ∈ β → PathIn A (fun z => z ∈ β) x y) →
        ∀ b c : ℕ, 1 ≤ b → b ≤ a → 1 ≤ c → c ≤ a → b ≠ c →
          (∃ x : ℕ, x ∈ β ∧ A b x ≠ 0) →
          (∃ x : ℕ, x ∈ β ∧ A c x ≠ 0) →
          0 < Ared b c ∧
          ((∃ x : ℕ, x ∈ β ∧ 0 < A x x) →
            (∃ x : ℕ, x ∈ β ∧ A b x ≠ 0) → 0 < Ared b b) ∧
          ((∃ x : ℕ, x ∈ β ∧ 0 < A x x) →
            (∃ x : ℕ, x ∈ β ∧ A c x ≠ 0) → 0 < Ared c c)))

end Audit.A3629s4
