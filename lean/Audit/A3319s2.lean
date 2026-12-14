import Mathlib

set_option autoImplicit false

namespace Audit.A3319s2

def CollinearPt (p q r : ℝ × ℝ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)
def GeneralPosition (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, p ≠ q → p ≠ r → q ≠ r → ¬ CollinearPt p q r
def InConvexPosition (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ q ∈ X, q ≠ p → a * p.1 + b * p.2 < a * q.1 + b * q.2
def claim_1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), GeneralPosition X →
    (∀ Y ⊆ X, Y.card = 4 → InConvexPosition Y) → InConvexPosition X

end Audit.A3319s2
