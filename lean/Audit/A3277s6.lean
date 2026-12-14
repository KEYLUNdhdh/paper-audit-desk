import Mathlib

set_option autoImplicit false

namespace Audit.A3277s6

def digInt (M : ℤ) (i : ℕ) (a : ℤ) : ℤ := (a / M ^ i) % M

def setA1 (n : ℕ) (M : ℤ) : Set ℤ := {a | 0 ≤ a ∧ a < M ^ n ∧ ∀ i : ℕ, i < n → digInt M i a = 0 ∨ digInt M i a = 1 ∨ digInt M i a = 3}

def setB1 (n : ℕ) (M : ℤ) : Set ℤ := {a | 0 ≤ a ∧ a < M ^ n ∧ ∀ i : ℕ, i < n → digInt M i a = 0 ∨ digInt M i a = 1 ∨ digInt M i a = 3}

def setC1 (n : ℕ) (M : ℤ) : Set ℤ := {c | 0 ≤ c ∧ c < M ^ n ∧ ∀ i : ℕ, i < n → digInt M i c = 1 ∨ digInt M i c = 3 ∨ digInt M i c = 4}

def setG1 (n : ℕ) (M : ℤ) : Set (ℤ × ℤ) := {p | p.1 ∈ setA1 n M ∧ p.2 ∈ setB1 n M ∧ ∀ i : ℕ, i < n → digInt M i p.1 ≠ digInt M i p.2}

def sumSet1 (n : ℕ) (M : ℤ) : Set ℤ := {x | ∃ p ∈ setG1 n M, p.1 + p.2 = x}

def diffSet1 (n : ℕ) (M : ℤ) : Set ℤ := {x | ∃ p ∈ setG1 n M, p.1 - p.2 = x}

def claim_1 : Prop := ∀ n : ℕ, ∀ M : ℤ, 7 ≤ M → setA1 n M = setB1 n M ∧ Set.ncard (setA1 n M) = 3 ^ n ∧ Set.ncard (setB1 n M) = 3 ^ n ∧ Set.ncard (setC1 n M) = 3 ^ n ∧ Set.ncard (sumSet1 n M) ≤ 3 ^ n ∧ Set.ncard (diffSet1 n M) = Set.ncard (setG1 n M) ∧ Set.ncard (setG1 n M) = 6 ^ n ∧ Set.ncard (diffSet1 n M) = 6 ^ n ∧ (3 ^ n : ℝ) ^ (Real.log 6 / Real.log 3) = (6 ^ n : ℝ)

end Audit.A3277s6
