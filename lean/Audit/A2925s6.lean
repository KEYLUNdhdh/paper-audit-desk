import Mathlib

set_option autoImplicit false

namespace Audit.A2925s6

def HasRedEll3 (n : ℕ) (c : EuclideanSpace ℝ (Fin n) → Bool) : Prop :=
  ∃ x d : EuclideanSpace ℝ (Fin n), ‖d‖ = 1 ∧ c x ∧ c (x + d) ∧ c (x + (2 : ℝ) • d)

def HasBlueTranslateOfEveryTwoPoint (n : ℕ) (c : EuclideanSpace ℝ (Fin n) → Bool) : Prop :=
  ∀ a b : EuclideanSpace ℝ (Fin n), ∃ p : EuclideanSpace ℝ (Fin n), ¬ c (p + a) ∧ ¬ c (p + b)

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ c : EuclideanSpace ℝ (Fin n) → Bool,
    HasRedEll3 n c ∨ HasBlueTranslateOfEveryTwoPoint n c

end Audit.A2925s6
