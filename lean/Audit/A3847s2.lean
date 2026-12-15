import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s2

def T : ℝ := 0

def pzero : ℝ := 0

def ppos : ℕ → ℝ := fun _ => 0

def pneg : ℕ → ℝ := fun _ => 0

def J : ℝ → ℝ := fun _ => 0

def JFinite : ℝ → Prop := fun _ => True

def conditions_2 : Prop :=
  pzero = 0 ∧
  (∀ n : ℕ, ∃ C : ℝ, ∀ m : ℕ, m ≤ n → ∑ k ∈ Finset.range n, (k : ℝ) * ppos k ≤ C) ∧
  (∀ n : ℕ, ∃ C : ℝ, ∀ m : ℕ, m ≤ n → ∑ k ∈ Finset.range n, (k : ℝ) * pneg k ≤ C)

def claim_1 : Prop :=
  conditions_2 →
    (ConvexOn ℝ Set.univ J ∧
      ∃ m : ℝ, ∀ x : ℝ, J x ≥ J m)

end Audit.A3847s2
