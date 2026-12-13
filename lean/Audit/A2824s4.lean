import Mathlib

set_option autoImplicit false

namespace Audit.A2824s4

def IsInjectiveMetric (Y : Type) [MetricSpace Y] : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → Y),
    LipschitzWith 1 f → ∃ g : B → Y, LipschitzWith 1 g ∧ ∀ a : A, g a = f a

def IsHyperconvex (X : Type) [MetricSpace X] : Prop :=
  ∀ (I : Type) (x : I → X) (r : I → ℝ),
    (∀ i j : I, dist (x i) (x j) ≤ r i + r j) →
    ∃ y : X, ∀ i : I, dist y (x i) ≤ r i

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X], IsInjectiveMetric X ↔ IsHyperconvex X

end Audit.A2824s4
