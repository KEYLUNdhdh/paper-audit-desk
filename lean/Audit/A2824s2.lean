import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s2

noncomputable def supDist (X : Type*) [MetricSpace X] (f g : X → ℝ) : ℝ :=
  ⨆ x : X, |f x - g x|

def DeltaSet (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y : X, f x + f y ≥ dist x y}

def ExtSet (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f ∈ DeltaSet X | ∀ g ∈ DeltaSet X, (∀ x, g x ≤ f x) → g = f}

def CanEmb (X : Type*) [MetricSpace X] : X → (X → ℝ) :=
  fun y x => dist x y

def IsDeltaHyperbolic (X : Type*) [MetricSpace X] (δ : ℝ) : Prop :=
  ∀ w x y z : X,
    dist w x + dist y z ≤ max (dist w y + dist x z) (dist x y + dist w z) + δ

def SetHyperbolic (X : Type*) [MetricSpace X] (Y : Set (X → ℝ)) (δ : ℝ) : Prop :=
  ∀ e f g h : X → ℝ, e ∈ Y → f ∈ Y → g ∈ Y → h ∈ Y →
    supDist X e f + supDist X g h ≤
      max (supDist X e g + supDist X f h) (supDist X f g + supDist X e h) + δ

def WithinDist (X : Type*) [MetricSpace X] (Y : Set (X → ℝ)) (δ : ℝ) : Prop :=
  ∀ f ∈ Y, ∃ x : X, supDist X f (CanEmb X x) ≤ δ

def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ dist x y → dist (γ s) (γ t) = t - s

def IsDiscretelyGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ n : ℕ, dist x y = (n : ℝ) ∧
    ∃ γ : Fin (n + 1) → X, γ 0 = x ∧ γ ⟨n, Nat.lt_succ_self n⟩ = y ∧
      ∀ i j : Fin (n + 1), dist (γ i) (γ j) = |(i.val : ℝ) - (j.val : ℝ)|

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X] (δ : ℝ),
    IsDeltaHyperbolic X δ →
    (SetHyperbolic X (ExtSet X) δ ∧
      (IsGeodesic X → WithinDist X (ExtSet X) δ) ∧
      (IsDiscretelyGeodesic X → WithinDist X (ExtSet X) (δ + 1/2)))

end Audit.A2824s2
