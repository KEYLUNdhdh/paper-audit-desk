import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s15

def D_set (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y, f x + f y ≥ dist x y}

def Ex_set (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | (∀ x y, f x + f y ≥ dist x y) ∧ (∀ x, ∃ y, f x + f y = dist x y)}

def E_set (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | (∀ x y, f x + f y ≥ dist x y) ∧
        (∀ g, (∀ x y, g x + g y ≥ dist x y) → (∀ x, g x ≤ f x) → g = f)}

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X],
  (∀ x y : X, ∃ n : ℕ, dist x y = (n : ℝ)) →
  ∀ f : X → ℝ, f ∈ E_set X →
  ∀ m : ℕ, m ≥ 1 →
  ∃ f' : X → ℝ, f' ∈ Ex_set X ∧
    (∀ x : X, ∃ k : ℤ, f' x = (k : ℝ) / (m : ℝ)) ∧
    (∀ x : X, |f x - f' x| ≤ 1 / (2 * (m : ℝ)))

end Audit.A2824s15
