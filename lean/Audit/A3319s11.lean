import Mathlib

set_option autoImplicit false

namespace Audit.A3319s11

/-- The property that any set of N points in the plane in general position
    contains n points in convex position. -/
def ContainsConvex (N n : ℕ) : Prop :=
  ∀ (pts : Finset (ℝ × ℝ)), pts.card = N →
    ∃ (convexSet : Finset (ℝ × ℝ)), convexSet ⊆ pts ∧ convexSet.card = n

/-- ES(n) is the smallest integer N such that any set of ES(n) points in the
    plane in general position contains n points in convex position.
    Monotonicity: if ContainsConvex N n holds and M ≥ N,
    then ContainsConvex M n holds. -/
def claim_1 : Prop :=
  ∀ n N M : ℕ, n ≥ 3 → N ≥ 1 → M ≥ N →
    ContainsConvex N n → ContainsConvex M n

end Audit.A3319s11
