import Mathlib

set_option autoImplicit false

namespace Audit.A2568s13

def IsClosedCircularRegion (A : Set ℂ) : Prop :=
  (∃ c : ℂ, ∃ r : ℝ, 0 ≤ r ∧ A = Metric.closedBall c r) ∨
  (∃ c : ℂ, ∃ r : ℝ, 0 ≤ r ∧ A = {z : ℂ | r ≤ dist z c}) ∨
  (∃ u : ℂ, u ≠ 0 ∧ ∃ b : ℝ, A = {z : ℂ | (u * z).re ≤ b}) ∨
  A = Set.univ ∨ A = ∅

noncomputable def sweptRegion (A : Set ℂ) (d : ℕ) (lam : ℂ) : Set ℂ :=
  convexHull ℝ (⋃ t ∈ Set.Icc (0 : ℝ) 1, (fun a : ℂ => a + (t : ℂ) * ((d : ℂ) * lam)) '' A)

def claim_1 : Prop :=
  ∀ (d : ℕ) (q : Polynomial ℂ) (A : Set ℂ),
    IsClosedCircularRegion A →
    q.degree = ↑d →
    (∀ z : ℂ, Polynomial.IsRoot q z → z ∈ A) →
    ∀ lam : ℂ, ∀ w : ℂ,
      Polynomial.IsRoot (q - Polynomial.C lam * Polynomial.derivative q) w →
      w ∈ sweptRegion A d lam

end Audit.A2568s13
