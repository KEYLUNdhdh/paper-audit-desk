import Mathlib

set_option autoImplicit false

namespace Audit.A2824s2

def DeltaSet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y : X, dist x y ≤ f x + f y}

def ESet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | f ∈ DeltaSet X ∧ ∀ g ∈ DeltaSet X, (∀ x : X, g x ≤ f x) → g = f}

noncomputable def dSup (X : Type) (f g : X → ℝ) : ℝ :=
  ⨆ x : X, |f x - g x|

def Hyp (X : Type) [MetricSpace X] (δ : ℝ) : Prop :=
  ∀ w x y z : X, dist w x + dist y z ≤ max (dist w y + dist x z) (dist x y + dist w z) + δ

def Geodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X,
    (∀ s t : ℝ, s ∈ Set.Icc 0 (dist x y) → t ∈ Set.Icc 0 (dist x y) →
      dist (γ s) (γ t) = |s - t|) ∧ γ 0 = x ∧ γ (dist x y) = y

def DiscreteGeodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ n : ℕ, dist x y = (n : ℝ) ∧ ∃ γ : ℕ → X,
    γ 0 = x ∧ γ n = y ∧ ∀ i j : ℕ, i ≤ n → j ≤ n →
      dist (γ i) (γ j) = |(i : ℝ) - (j : ℝ)|

noncomputable def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X] (δ : ℝ), 0 ≤ δ → Hyp X δ →
    (∀ f ∈ ESet X, ∀ g ∈ ESet X, ∀ h ∈ ESet X, ∀ k ∈ ESet X,
      dSup X f g + dSup X h k ≤
        max (dSup X f h + dSup X g k) (dSup X f k + dSup X g h) + δ) ∧
    ((Geodesic X →
      ∀ f ∈ ESet X, ∃ x : X, dSup X f (fun y => dist y x) ≤ δ) ∧
    (DiscreteGeodesic X →
      ∀ f ∈ ESet X, ∃ x : X, dSup X f (fun y => dist y x) ≤ δ + 1 / 2))

end Audit.A2824s2
