import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2745s4

noncomputable def planeLine (p v : ℝ × ℝ) : Set (ℝ × ℝ) := {q | ∃ t : ℝ, q = p + t • v}

def isLine (L : Set (ℝ × ℝ)) : Prop :=
  ∃ p v : ℝ × ℝ, v ≠ 0 ∧ L = planeLine p v

def determinedBy (P : Finset (ℝ × ℝ)) (L : Set (ℝ × ℝ)) : Prop :=
  isLine L ∧ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p ∈ L ∧ q ∈ L

noncomputable def dCount (P : Finset (ℝ × ℝ)) (p : ℝ × ℝ) : ℕ :=
  Set.ncard {L | determinedBy P L ∧ p ∈ L}

def claim_1 : Prop :=
  ∀ (n : ℕ) (P : Finset (ℝ × ℝ)), P.card = n →
    ¬ ∃ L, isLine L ∧ (P : Set (ℝ × ℝ)) ⊆ L →
      ∃ p ∈ P, Real.sqrt (n : ℝ) ≤ (dCount P p : ℝ)

end Audit.A2745s4
