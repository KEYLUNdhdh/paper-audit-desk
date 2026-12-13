import Mathlib

set_option autoImplicit false

namespace Audit.A2745s1

abbrev Point := ℝ × ℝ

abbrev PlaneLine := Set Point

def onLine (p q z : Point) : Prop :=
  (p.2 - q.2) * (z.1 - p.1) = (q.1 - p.1) * (z.2 - p.2)

def lineThrough (p q : Point) : Set Point :=
  {z | onLine p q z}

def determinedLine (P : Finset Point) (L : PlaneLine) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ L = lineThrough p q

noncomputable def richLineCount (A : Finset PlaneLine) (P : Finset Point) (r : ℕ) : ℕ := by
  classical
  exact (A.filter fun L : PlaneLine => (P.filter fun z : Point => z ∈ L).card = r).card

noncomputable def claim_1 : Prop :=
  ∀ (P : Finset Point) (n : ℕ) (A : Finset PlaneLine),
    P.card = n →
    (∀ L, L ∈ A → determinedLine P L) →
    (∀ L, determinedLine P L → L ∈ A) →
    ∑ r ∈ Finset.range (n + 1),
        Nat.choose r 2 * richLineCount A P r = Nat.choose n 2

end Audit.A2745s1
