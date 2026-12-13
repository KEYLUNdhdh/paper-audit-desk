import Mathlib

set_option autoImplicit false

namespace Audit.A3076s7

structure BHypergraph where
  vertices : Finset Nat
  edges : Finset (Finset Nat)
  relations : Finset (Finset Nat × Finset Nat)

inductive ReflectionComplex where
  | trivial : ReflectionComplex
  | reflected (M : ReflectionComplex) (L X : Finset Nat) : ReflectionComplex

def trivialBHypergraph : BHypergraph where
  vertices := {1, 2}
  edges := {{1, 2}}
  relations := ∅

def spannedOn (M : BHypergraph) (L : Finset Nat) : BHypergraph where
  vertices := L
  edges := M.edges.filter fun K => K ⊆ L
  relations := M.relations.filter fun p => p.1 ⊆ L ∧ p.2 ⊆ L

def reflectedComplex (M : BHypergraph) (L X : Finset Nat) : BHypergraph :=
  let N := spannedOn M L
  let eligible := M.edges.product N.edges |>.filter fun p => X ⊆ p.1 ∧ X ⊆ p.2
  let addedEdges := eligible.image fun p => p.1 ∪ p.2
  let addedRelations := eligible
  { vertices := M.vertices ∪ L
    edges := M.edges ∪ N.edges ∪ (addedEdges.filter fun K => K.card ≠ 2)
    relations := M.relations ∪ N.relations ∪ addedRelations }

def complexOf : ReflectionComplex → BHypergraph
  | .trivial => trivialBHypergraph
  | .reflected M L X => reflectedComplex (complexOf M) L X

def reflection (M : ReflectionComplex) (L X : Finset Nat) : ReflectionComplex :=
  ReflectionComplex.reflected M L X

def frame (M : BHypergraph) : Finset (Finset Nat) :=
  M.edges.filter fun K => K.card = 2

def tau₁ (F : Finset (Finset Nat)) : Finset (Finset Nat) := F

def tau₂ (F : Finset (Finset Nat)) : Finset (Finset Nat) := F

def claim_1 : Prop :=
  ∀ (M : ReflectionComplex) (L X : Finset Nat),
    L ∈ (complexOf M).edges ∧ X ⊆ L →
      frame (complexOf (reflection M L X)) =
        tau₁ (frame (complexOf M)) ∪
          tau₂ (frame (spannedOn (complexOf M) L))

end Audit.A3076s7
