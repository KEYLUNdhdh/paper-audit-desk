import Mathlib

set_option autoImplicit false

namespace Audit.A2824s15

def DeltaPred {X : Type*} [MetricSpace X] (f : X → ℝ) : Prop :=
  ∀ x y : X, dist x y ≤ f x + f y

def ESet {X : Type*} [MetricSpace X] : Set (X → ℝ) :=
  { f : X → ℝ | DeltaPred f ∧
      ∀ g : X → ℝ, DeltaPred g → (∀ x : X, g x ≤ f x) → g = f }

def ExSet {X : Type*} [MetricSpace X] : Set (X → ℝ) :=
  { f : X → ℝ | DeltaPred f ∧
      ∀ x : X, ∃ y : X, f x + f y = dist x y }

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X] [Nonempty X],
    (∀ x y : X, ∃ k : ℤ, dist x y = k) →
    ∀ f : X → ℝ, f ∈ ESet (X := X) →
    ∀ m : ℤ, 1 ≤ m →
      ∃ f' : X → ℝ, f' ∈ ExSet (X := X) ∧
        (∀ x : X, ∃ k : ℤ, f' x = k / m) ∧
        ∀ x : X, |f x - f' x| ≤ 1 / (2 * m)

end Audit.A2824s15
