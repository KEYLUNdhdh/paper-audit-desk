import Mathlib

set_option autoImplicit false

namespace Audit.A3336s27

def IsBoundedGeometry (X : Type) [PseudoMetricSpace X] : Prop :=
  ∀ r : ℝ, r > 0 → ∃ N : ℕ, ∀ x : X, Set.ncard (Metric.ball x r) ≤ N

def HasPropertyA (X : Type) [PseudoMetricSpace X] : Prop :=
  ∃ (f : X → X → ℝ),
    (∀ x y : X, f x y ≥ 0) ∧
    (∀ x : X, f x x = 1) ∧
    (∀ R : ℝ, R > 0 → ∃ S : ℝ, ∀ a b : X, dist a b ≤ R → ∀ y : X, |f a y - f b y| ≤ S)

def IsExact (X : Type) [PseudoMetricSpace X] : Prop :=
  ∀ R : ℝ, R > 0 → ∀ ε : ℝ, ε > 0 →
  ∃ (U : Set (Set X)) (ψ : X → Set X → ℝ),
    U.Countable ∧
    (∀ x : X, ∃ s ∈ U, ψ x s > 0) ∧
    (∀ x : X, ∀ s : Set X, ψ x s > 0 → x ∈ s) ∧
    (∀ x y : X, dist x y ≤ R → ∑' s : Set X, |ψ x s - ψ y s| ≤ ε)

def claim_1 : Prop :=
  (∀ (X : Type) [PseudoMetricSpace X], HasPropertyA X → IsExact X) ∧
  (∀ (X : Type) [PseudoMetricSpace X], IsBoundedGeometry X → IsExact X → HasPropertyA X)

end Audit.A3336s27
