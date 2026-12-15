import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s7

def DPred (X : Type) [MetricSpace X] (f : X → ℝ) : Prop :=
  ∀ x y : X, dist x y ≤ f x + f y

def DlType (X : Type) [MetricSpace X] : Type :=
  { f : X → ℝ // DPred X f ∧ ∀ x y : X, |f x - f y| ≤ dist x y }

def EType (X : Type) [MetricSpace X] : Type :=
  { f : X → ℝ // DPred X f ∧ ∀ g : X → ℝ, DPred X g → (∀ x : X, g x ≤ f x) → g = f }

def IsInjDist (Y : Type) (dY : Y → Y → ℝ) : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → Y),
    (∀ a1 a2 : A, dY (f a1) (f a2) ≤ dist a1 a2) →
    ∃ g : B → Y,
      (∀ a : A, g a.1 = f a) ∧ ∀ b1 b2 : B, dY (g b1) (g b2) ≤ dist b1 b2

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X],
    IsInjDist (DlType X) (fun f g => ⨆ x : X, |f.1 x - g.1 x|) ∧
      IsInjDist (EType X) (fun f g => ⨆ x : X, |f.1 x - g.1 x|)

end Audit.A2824s7
