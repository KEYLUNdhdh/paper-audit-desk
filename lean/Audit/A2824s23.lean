import Mathlib

set_option autoImplicit false

namespace Audit.A2824s23

def Interval (X : Type) [MetricSpace X] (x y : X) : Set X :=
  {v | dist x v + dist v y = dist x y}

def DiscreteGeodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ n : ℕ, dist x y = (n : ℝ) ∧ ∃ γ : ℕ → X,
    γ 0 = x ∧ γ n = y ∧ ∀ i j : ℕ, i ≤ n → j ≤ n →
      dist (γ i) (γ j) = |(i : ℝ) - (j : ℝ)|

noncomputable def hdist (X : Type) [MetricSpace X] (s t : Set X) : ℝ :=
  max (⨆ x : s, ⨅ y : t, dist x.1 y.1) (⨆ y : t, ⨅ x : s, dist x.1 y.1)

def StableIntervals (X : Type) [MetricSpace X] (β : ℝ) : Prop :=
  ∀ x y y' : X, dist y y' = 1 → hdist X (Interval X x y) (Interval X x y') ≤ β

noncomputable def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (β : ℝ), 0 ≤ β →
    DiscreteGeodesic X → StableIntervals X β →
    ∀ x y z : X, ∃ v ∈ Interval X x y,
      dist v z ≤ β * 2 * ((dist x z + dist y z - dist x y) / 2)

end Audit.A2824s23
