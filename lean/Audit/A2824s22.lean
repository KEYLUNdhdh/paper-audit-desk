import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s22

def Interval {X : Type*} [MetricSpace X] (x y : X) : Set X :=
  {v | dist x v + dist v y = dist x y}

def Cone {X : Type*} [MetricSpace X] (x v : X) : Set X :=
  {y | v ∈ Interval x y}

def DiscretelyGeodesic (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ n : ℤ, dist x y = n) ∧
  ∀ x y : X, ∃ (n : ℕ) (γ : ℕ → X),
    dist x y = (n : ℝ) ∧ γ 0 = x ∧ γ n = y ∧
    ∀ i j : ℕ, i ≤ n → j ≤ n → dist (γ i) (γ j) = |(i : ℝ) - (j : ℝ)|

def StableIntervals (X : Type*) [MetricSpace X] (β : ℝ) : Prop :=
  ∀ x y y' : X, dist y y' = 1 →
    Metric.hausdorffDist (Interval x y) (Interval x y') ≤ β

def Ffun {X : Type*} [MetricSpace X] (x v : X) : X → ℝ :=
  fun u => dist u x - dist v x

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (β : ℝ), 0 ≤ β →
    StableIntervals X β → DiscretelyGeodesic X →
    ∀ x x' v : X,
      ((∀ u ∈ Metric.closedBall v β, Ffun x v u ≤ Ffun x' v u) →
          Cone x v ⊆ Cone x' v) ∧
      ((∀ u ∈ Metric.closedBall v β, Ffun x v u = Ffun x' v u) →
          Cone x v = Cone x' v)

end Audit.A2824s22
