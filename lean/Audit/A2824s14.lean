import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s14

def DeltaX (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y : X, f x + f y ≥ dist x y}

def EdgeSet {X : Type*} [MetricSpace X] (f : X → ℝ) : Set (X × X) :=
  {p | f p.1 + f p.2 = dist p.1 p.2}

def UnionOfEdges {X : Type*} (A : Set (X × X)) : Set X :=
  {x | ∃ y : X, (x, y) ∈ A ∨ (y, x) ∈ A}

def ExX (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f ∈ DeltaX X | UnionOfEdges (EdgeSet f) = Set.univ}

def AdmissibleSet {X : Type*} [MetricSpace X] (A : Set (X × X)) : Prop :=
  ∃ f ∈ ExX X, EdgeSet f = A

def HA {X : Type*} [MetricSpace X] (A : Set (X × X)) : Set (X → ℝ) :=
  {g | ∀ p ∈ A, g p.1 + g p.2 = dist p.1 p.2}

def PA {X : Type*} [MetricSpace X] (A : Set (X × X)) : Set (X → ℝ) :=
  ExX X ∩ HA A

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X],
  (∀ f₀ f₁ : X → ℝ, f₀ ∈ ExX X → f₁ ∈ ExX X → ∀ lam : ℝ, 0 < lam → lam < 1 →
    let f := fun x => (1 - lam) * f₀ x + lam * f₁ x
    f ∈ DeltaX X ∧ EdgeSet f = EdgeSet f₀ ∩ EdgeSet f₁ ∧
    (f ∈ ExX X ↔ UnionOfEdges (EdgeSet f₀ ∩ EdgeSet f₁) = Set.univ)) ∧
  (∀ A₀ A₁ : Set (X × X), AdmissibleSet A₀ → AdmissibleSet A₁ →
    ((∃ A : Set (X × X), AdmissibleSet A ∧ PA A₀ ∪ PA A₁ ⊆ PA A) ↔
     UnionOfEdges (A₀ ∩ A₁) = Set.univ) ∧
    ((∃ A : Set (X × X), AdmissibleSet A ∧ PA A₀ ∪ PA A₁ ⊆ PA A) ↔
     AdmissibleSet (A₀ ∩ A₁)) ∧
    (AdmissibleSet (A₀ ∩ A₁) → PA A₀ ∪ PA A₁ ⊆ PA (A₀ ∩ A₁)))

end Audit.A2824s14
