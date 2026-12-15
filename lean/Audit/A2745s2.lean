import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2745s2

noncomputable def planeLine (p v : ℝ × ℝ) : Set (ℝ × ℝ) := {q | ∃ t : ℝ, q = p + t • v}

def isLine (L : Set (ℝ × ℝ)) : Prop :=
  ∃ p v : ℝ × ℝ, v ≠ 0 ∧ L = planeLine p v

def determinedBy (P : Finset (ℝ × ℝ)) (L : Set (ℝ × ℝ)) : Prop :=
  isLine L ∧ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p ∈ L ∧ q ∈ L

noncomputable def richCount (P : Finset (ℝ × ℝ)) (r : ℕ) : ℕ :=
  Set.ncard {L | determinedBy P L ∧ Set.ncard ((P : Set (ℝ × ℝ)) ∩ L) = r}

noncomputable def dCount (P : Finset (ℝ × ℝ)) (p : ℝ × ℝ) : ℕ :=
  Set.ncard {L | determinedBy P L ∧ p ∈ L}

def claim_1 : Prop :=
  ∀ (n : ℕ) (P : Finset (ℝ × ℝ)), P.card = n →
    ∑ p ∈ P, dCount P p = ∑' r : ℕ, (if 2 ≤ r then r * richCount P r else 0)

end Audit.A2745s2
