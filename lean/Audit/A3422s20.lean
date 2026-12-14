import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s20

def IsClosedMonoid {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (S : Set (D → D)) : Prop :=
  IsClosed S ∧ id ∈ S ∧ ∀ f ∈ S, ∀ g ∈ S, (f ∘ g) ∈ S

def GeneratedBy {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (M : Set (D → D)) (f : D → D) (N : Set (D → D)) : Prop :=
  IsClosedMonoid N ∧ M ∪ {f} ⊆ N ∧
    ∀ R : Set (D → D), IsClosedMonoid R → M ∪ {f} ⊆ R → N ⊆ R

def MinimalAbove {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (M N : Set (D → D)) : Prop :=
  IsClosedMonoid M ∧ IsClosedMonoid N ∧ M ⊂ N ∧ M ≠ N ∧
    ∀ R : Set (D → D), IsClosedMonoid R → M ⊂ R → M ≠ R → R ⊆ N → R = N

def claim_1 : Prop :=
  ∀ {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (M N : Set (D → D)), MinimalAbove M N →
    ∃ f : D → D, f ∈ N ∧ f ∉ M ∧ GeneratedBy M f N

end Audit.A3422s20
