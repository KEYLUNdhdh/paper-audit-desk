import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2728s60

def lMultiple (a n : ℕ) : Prop :=
  ∃ b : ℕ, n = b * a ∧ ∀ p : ℕ, Nat.Prime p → p ∣ b → ∀ r : ℕ, Nat.Prime r → r ∣ a → r ≤ p

def lPrimitive (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ¬ lMultiple a a'

def leastPrimeFactorEq (q a : ℕ) : Prop :=
  Nat.Prime q ∧ q ∣ a ∧ ∀ p : ℕ, Nat.Prime p → p ∣ a → q ≤ p

noncomputable def fSet (S : Set ℕ) : ℝ :=
  ∑' x : S, 1 / (((x : ℕ) : ℝ) * Real.log ((x : ℕ) : ℝ))

noncomputable def fNat (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * Real.log (n : ℝ))

noncomputable def densityL (q : ℕ) : ℝ :=
  (1 / (q : ℝ)) * ∏ p ∈ Finset.filter Nat.Prime (Finset.range q), (1 - 1 / (p : ℝ))

def claim_1 : Prop :=
  ∀ (A : Set ℕ) (q : ℕ), (∀ a ∈ A, 1 < a) → lPrimitive A → Nat.Prime q →
    fSet {a : ℕ | a ∈ A ∧ leastPrimeFactorEq q a} <
      max (fNat q) (Real.exp Real.eulerMascheroniConstant * densityL q)

end Audit.A2728s60
