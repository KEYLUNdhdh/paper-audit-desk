import Mathlib

set_option autoImplicit false

namespace Audit.A2900s1

def CoarselyLipschitz {X : Type*} [MetricSpace X] (K : ℝ)
    (f : X → X) : Prop :=
  Continuous f ∧
  ∀ x y : X,
    dist x y / K ≤ dist (f x) (f y) ∧
    dist (f x) (f y) ≤ K * dist x y

def ProperMap {X : Type*} [MetricSpace X] (f : X → X) : Prop :=
  ∀ s : Set X, IsCompact s → IsCompact (f ⁻¹' s)

def HausdorffDistLe {X : Type*} [MetricSpace X] (s t : Set X) (C : ℝ) : Prop :=
  (∀ x ∈ s, ∃ y ∈ t, dist x y ≤ C) ∧
  (∀ y ∈ t, ∃ x ∈ s, dist x y ≤ C)

def claim_1 : Prop :=
  ∀ (K : ℝ) (n : ℕ), 1 ≤ K → 1 ≤ n →
    ∃ C : ℝ, ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      CoarselyLipschitz K f → ProperMap f →
      HausdorffDistLe (Set.range f) (Set.univ) C

end Audit.A2900s1
