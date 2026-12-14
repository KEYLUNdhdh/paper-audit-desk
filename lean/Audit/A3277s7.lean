import Mathlib

set_option autoImplicit false

namespace Audit.A3277s7

def digInt (M : ℤ) (i : ℕ) (a : ℤ) : ℤ := (a / M ^ i) % M

def setA2 (n : ℕ) (M : ℤ) : Set ℤ := {a | 0 ≤ a ∧ a < M ^ n ∧ ∀ i : ℕ, i < n → digInt M i a = 0 ∨ digInt M i a = 2 ∨ digInt M i a = 3 ∨ digInt M i a = 4}

def setB2 (n : ℕ) (M : ℤ) : Set ℤ := {b | 0 ≤ b ∧ b < M ^ n ∧ ∀ i : ℕ, i < n → digInt M i b = 0 ∨ digInt M i b = 1 ∨ digInt M i b = 2 ∨ digInt M i b = 3}

def setC2 (n : ℕ) (M : ℤ) : Set ℤ := {c | 0 ≤ c ∧ c < M ^ n ∧ ∀ i : ℕ, i < n → digInt M i c = 2 ∨ digInt M i c = 3 ∨ digInt M i c = 4 ∨ digInt M i c = 5}

def setD2 (n : ℕ) (M : ℤ) : Set ℤ := {d | 0 ≤ d ∧ d < M ^ n ∧ ∀ i : ℕ, i < n → digInt M i d = 4 ∨ digInt M i d = 5 ∨ digInt M i d = 6 ∨ digInt M i d = 8}

def setG2 (n : ℕ) (M : ℤ) : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ p.1 < M ^ n ∧ 0 ≤ p.2 ∧ p.2 < M ^ n ∧ ∀ i : ℕ, i < n → (digInt M i p.1 = 4 ∧ digInt M i p.2 = 0) ∨ (digInt M i p.1 = 2 ∧ digInt M i p.2 = 1) ∨ (digInt M i p.1 = 3 ∧ digInt M i p.2 = 1) ∨ (digInt M i p.1 = 4 ∧ digInt M i p.2 = 1) ∨ (digInt M i p.1 = 0 ∧ digInt M i p.2 = 2) ∨ (digInt M i p.1 = 2 ∧ digInt M i p.2 = 2) ∨ (digInt M i p.1 = 0 ∧ digInt M i p.2 = 3) ∨ (digInt M i p.1 = 2 ∧ digInt M i p.2 = 3)}

def sumSet2 (n : ℕ) (M : ℤ) : Set ℤ := {x | ∃ p ∈ setG2 n M, p.1 + p.2 = x}

def doubledSet2 (n : ℕ) (M : ℤ) : Set ℤ := {x | ∃ p ∈ setG2 n M, p.1 + 2 * p.2 = x}

def diffSet2 (n : ℕ) (M : ℤ) : Set ℤ := {x | ∃ p ∈ setG2 n M, p.1 - p.2 = x}

def claim_1 : Prop := ∀ n : ℕ, ∀ M : ℤ, 8 < M → Set.ncard (setA2 n M) = 4 ^ n ∧ Set.ncard (setB2 n M) = 4 ^ n ∧ Set.ncard (setC2 n M) = 4 ^ n ∧ Set.ncard (setD2 n M) = 4 ^ n ∧ Set.ncard (sumSet2 n M) ≤ 4 ^ n ∧ Set.ncard (doubledSet2 n M) ≤ 4 ^ n ∧ Set.ncard (setG2 n M) = 8 ^ n ∧ Set.ncard (diffSet2 n M) = 8 ^ n ∧ (4 ^ n : ℝ) ^ (Real.log 8 / Real.log 4) = (8 ^ n : ℝ) ∧ (4 ^ n : ℝ) ^ (Real.log 8 / Real.log 4) = (4 ^ n : ℝ) ^ (2 - 0.5 : ℝ)

end Audit.A3277s7
