import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s12

def IsOneLip {A B : Type} [MetricSpace A] [MetricSpace B] (f : A → B) : Prop :=
  ∀ a1 a2 : A, dist (f a1) (f a2) ≤ dist a1 a2

def IsInjectiveSpace (X : Type) [MetricSpace X] : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → X),
    IsOneLip f → ∃ fb : B → X, IsOneLip fb ∧ ∀ a : A, fb a.1 = f a

def IsIsoFun {X : Type} [MetricSpace X] (L : X → X) : Prop :=
  ∀ x y : X, dist (L x) (L y) = dist x y

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X], IsInjectiveSpace X →
    ∃ gam : X → X → ℝ → X,
      (∀ x y : X, gam x y 0 = x ∧ gam x y 1 = y) ∧
      (∀ x y : X, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        dist (gam x y s) (gam x y t) = (t - s) * dist x y) ∧
      (∀ x y x' y' : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        dist (gam x y t) (gam x' y' t) ≤ (1 - t) * dist x x' + t * dist y y') ∧
      (∀ x y : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gam x y t = gam y x (1 - t)) ∧
      ∀ (L : X → X), IsIsoFun L → ∀ x y : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        L (gam x y t) = gam (L x) (L y) t

end Audit.A2824s12
