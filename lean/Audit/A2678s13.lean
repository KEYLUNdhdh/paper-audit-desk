import Mathlib

set_option autoImplicit false

namespace Audit.A2678s13

def IsClosedCircularRegion (A : Set ℂ) : Prop :=
  ∃ center : ℂ, ∃ radius : ℝ, 0 ≤ radius ∧ A = Metric.closedBall center radius

def SweptRegion (A : Set ℂ) (d : ℕ) (lam : ℂ) : Set ℂ :=
  {z | ∃ a ∈ A, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = a + (t : ℂ) * ((d : ℂ) * lam)}

def claim_1 : Prop :=
  ∀ (d : ℕ) (q : Polynomial ℂ) (A : Set ℂ) (lam : ℂ),
    IsClosedCircularRegion A →
    q.natDegree = d →
    (∀ z : ℂ, Polynomial.eval z q = 0 → z ∈ A) →
    ∀ z : ℂ,
      Polynomial.eval z (q - Polynomial.C lam * Polynomial.derivative q) = 0 →
      z ∈ SweptRegion A d lam

end Audit.A2678s13
