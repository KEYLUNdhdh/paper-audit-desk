import Mathlib

set_option autoImplicit false

namespace Audit.A2573s6

def SatisfiesFn (n : ℕ) (x : ℕ → Bool) : Prop :=
  ∀ a b c : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ 1 ≤ c ∧ c ≤ n ∧ a ^ 2 + b ^ 2 = c ^ 2 →
    ((x a = true ∨ x b = true ∨ x c = true) ∧ (x a = false ∨ x b = false ∨ x c = false))

def PartitionTripleFree (n : ℕ) (pos neg : Set ℕ) : Prop :=
  (∀ i : ℕ, i ∈ pos → 1 ≤ i ∧ i ≤ n) ∧
  (∀ i : ℕ, i ∈ neg → 1 ≤ i ∧ i ≤ n) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ n → ((i ∈ pos ∧ i ∉ neg) ∨ (i ∈ neg ∧ i ∉ pos))) ∧
  (∀ a b c : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ 1 ≤ c ∧ c ≤ n ∧ a ^ 2 + b ^ 2 = c ^ 2 →
    ¬ (a ∈ pos ∧ b ∈ pos ∧ c ∈ pos)) ∧
  (∀ a b c : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ 1 ≤ c ∧ c ≤ n ∧ a ^ 2 + b ^ 2 = c ^ 2 →
    ¬ (a ∈ neg ∧ b ∈ neg ∧ c ∈ neg))

def claim_1 : Prop :=
  ∀ n : ℕ,
    ((∃ pos neg : Set ℕ, PartitionTripleFree n pos neg) ↔
      (∃ x : ℕ → Bool, SatisfiesFn n x)) ∧
    (∀ pos neg : Set ℕ, ∀ x : ℕ → Bool,
      (∀ i : ℕ, 1 ≤ i → i ≤ n → ((x i = true ↔ i ∈ pos) ∧ (x i = false ↔ i ∈ neg))) →
      (SatisfiesFn n x ↔ PartitionTripleFree n pos neg))

end Audit.A2573s6
