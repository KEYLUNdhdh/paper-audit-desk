import Mathlib

set_option autoImplicit false

namespace Audit.A2824s6

def DeltaSet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y : X, dist x y ≤ f x + f y}

def ESet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | f ∈ DeltaSet X ∧ ∀ g ∈ DeltaSet X, (∀ x : X, g x ≤ f x) → g = f}

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X],
    ∃ p : DeltaSet X → ESet X,
      (∀ f : DeltaSet X, ∀ x : X, (p f).1 x ≤ f.1 x) ∧
      (∀ f : DeltaSet X, f.1 ∈ ESet X → (p f).1 = f.1) ∧
      ∀ f g : DeltaSet X,
        (⨆ x : X, ENNReal.ofReal |(p f).1 x - (p g).1 x|) ≤
          ⨆ x : X, ENNReal.ofReal |f.1 x - g.1 x|

end Audit.A2824s6
