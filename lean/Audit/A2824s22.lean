import Mathlib

set_option autoImplicit false

namespace Audit.A2824s22

def Interval (X : Type) [MetricSpace X] (x y : X) : Set X :=
  {v | dist x v + dist v y = dist x y}

def Cone (X : Type) [MetricSpace X] (x v : X) : Set X :=
  {y | v ∈ Interval X x y}

def DiscreteGeodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ n : ℕ, dist x y = (n : ℝ) ∧ ∃ γ : ℕ → X,
    γ 0 = x ∧ γ n = y ∧ ∀ i j : ℕ, i ≤ n → j ≤ n →
      dist (γ i) (γ j) = |(i : ℝ) - (j : ℝ)|

noncomputable def hdist (X : Type) [MetricSpace X] (s t : Set X) : ℝ :=
  max (⨆ x : s, ⨅ y : t, dist x.1 y.1) (⨆ y : t, ⨅ x : s, dist x.1 y.1)

def StableIntervals (X : Type) [MetricSpace X] (β : ℝ) : Prop :=
  ∀ x y y' : X, dist y y' = 1 → hdist X (Interval X x y) (Interval X x y') ≤ β

def Ffun (X : Type) [MetricSpace X] (x v u : X) : ℝ :=
  dist u x - dist v x

noncomputable def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (β : ℝ), 0 ≤ β →
    DiscreteGeodesic X → StableIntervals X β →
    ∀ x x' v : X,
      ((∀ u ∈ Metric.closedBall v β, Ffun X x v u ≤ Ffun X x' v u) →
        Cone X x v ⊆ Cone X x' v) ∧
      ((∀ u ∈ Metric.closedBall v β, Ffun X x v u = Ffun X x' v u) →
        Cone X x v = Cone X x' v)

end Audit.A2824s22
