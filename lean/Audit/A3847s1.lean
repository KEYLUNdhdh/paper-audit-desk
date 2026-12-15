import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s1

def T : ℝ := 0

def pzero : ℝ := 0

def ppos : ℕ → ℝ := fun _ => 0

def pneg : ℕ → ℝ := fun _ => 0

def J : ℝ → ℝ := fun _ => 0

def JFinite : ℝ → Prop := fun _ => True

def conditions_1 : Prop :=
  pzero = 0 ∧
  (∀ n : ℕ, ∃ C : ℝ, ∀ m : ℕ, m ≤ n → ∑ k ∈ Finset.range n, (k : ℝ) * ppos k ≤ C) ∧
  (∀ n : ℕ, ∃ C : ℝ, ∀ m : ℕ, m ≤ n → ∑ k ∈ Finset.range n, (k : ℝ) * pneg k ≤ C)

def claim_1 : Prop :=
  ((∀ m : ℝ, JFinite m) ↔ conditions_1) ∧
  (¬conditions_1 → ∀ m : ℝ, m ≠ 0 → ¬JFinite m)

end Audit.A3847s1
