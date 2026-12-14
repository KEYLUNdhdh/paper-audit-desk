import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s9

def EndSet (D : Type) (rels : ∀ k : Nat, Set (Fin k → D)) : Set (D → D) :=
  {f | ∀ k : Nat, ∀ r ∈ rels k, (fun i : Fin k => f (r i)) ∈ rels k}

def IsClosedMonoid (D : Type) [TopologicalSpace D] (S : Set (D → D)) : Prop :=
  id ∈ S ∧ (∀ f ∈ S, ∀ g ∈ S, (f ∘ g) ∈ S) ∧ IsClosed S

def IsMinimalAbove (D : Type) [TopologicalSpace D] (M N : Set (D → D)) : Prop :=
  IsClosedMonoid D M ∧ IsClosedMonoid D N ∧ M ⊂ N ∧
    (∀ R : Set (D → D), IsClosedMonoid D R → M ⊂ R → R ⊆ N → R = N)

def FiniteSignature (D : Type) (rels : ∀ k : Nat, Set (Fin k → D)) : Prop :=
  ∃ s : Finset Nat, ∀ k : Nat, k ∉ s → rels k = ∅

def claim_1 : Prop :=
  ∀ (D : Type) [TopologicalSpace D] [DiscreteTopology D]
    (relsTheta : ∀ k : Nat, Set (Fin k → D))
    (relsDelta : ∀ k : Nat, Set (Fin k → D))
    (ordered : Prop) (homogeneous : Prop) (ramsey : Prop) (reduct : Prop),
    ordered → homogeneous → ramsey → reduct →
    FiniteSignature D relsTheta → FiniteSignature D relsDelta →
    IsClosedMonoid D (EndSet D relsTheta) →
    (Finite {N : Set (D → D) // IsMinimalAbove D (EndSet D relsTheta) N} ∧
      ∀ R : Set (D → D), IsClosedMonoid D R → EndSet D relsTheta ⊆ R →
        ∃ N : Set (D → D), IsMinimalAbove D (EndSet D relsTheta) N ∧ N ⊆ R)

end Audit.A3422s9
