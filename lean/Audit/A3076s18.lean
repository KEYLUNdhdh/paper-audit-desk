import Mathlib

set_option autoImplicit false

namespace Audit.A3076s18

structure Graph where
  vertices : Finset Nat
  edges : Finset (Finset Nat)

structure BHypergraph where
  vertices : Finset Nat
  edges : Finset (Finset Nat)
  relations : Finset (Finset Nat × Finset Nat)

structure Scheme where
  frame : Graph
  edgeMarginal : Graph → Finset Nat → Prop
  conditionallyIndependent : Graph → Finset Nat → Finset Nat → Prop
  restrictionCoupling : Finset Nat → Prop

def IsCouplingStructure (f : Scheme) : Prop :=
  ∀ G e, G.edges.Nonempty → e ∈ G.edges → f.edgeMarginal G e

def Frame (N : BHypergraph) : Graph :=
  { vertices := N.vertices
    edges := N.edges.filter (fun K => K.card = 2) }

def CouplingFrames : Set Graph :=
  {g | ∃ f : Scheme, IsCouplingStructure f ∧ f.frame = g}

def claim_1 : Prop :=
  ∀ N : BHypergraph, Frame N ∈ CouplingFrames

end Audit.A3076s18
