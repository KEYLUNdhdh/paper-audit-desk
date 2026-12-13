import Mathlib

set_option autoImplicit false

namespace Audit.A2824s20

def Interval (X : Type) [MetricSpace X] (x y : X) : Set X :=
  {v | dist x v + dist v y = dist x y}

def Cone (X : Type) [MetricSpace X] (x v : X) : Set X :=
  {y | v ∈ Interval X x y}

def DeltaSet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y : X, dist x y ≤ f x + f y}

def ESet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | f ∈ DeltaSet X ∧ ∀ g ∈ DeltaSet X, (∀ x : X, g x ≤ f x) → g = f}

noncomputable def dSup (X : Type) (f g : X → ℝ) : ℝ :=
  ⨆ x : X, |f x - g x|

noncomputable def claim_1 : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (X : Set Y), X.Nonempty →
    (∀ x y : Y, ∃ z : Y, z ∈ Cone Y x y ∧ z ∈ X) →
    (∀ f ∈ ESet Y, ∃ g ∈ ESet X, ∀ x : X, g x = f x.1) ∧
    (∀ g ∈ ESet X, ∃ f ∈ ESet Y, ∀ x : X, g x = f x.1) ∧
    (∀ f ∈ ESet Y, ∀ f' ∈ ESet Y, ∀ g ∈ ESet X, ∀ g' ∈ ESet X,
      (∀ x : X, g x = f x.1) → (∀ x : X, g' x = f' x.1) →
      dSup Y f f' = dSup X g g') ∧
    (∀ f ∈ ESet Y, ∀ g ∈ ESet X, ∀ g' ∈ ESet X,
      (∀ x : X, g x = f x.1) → (∀ x : X, g' x = f x.1) → g = g')

end Audit.A2824s20
