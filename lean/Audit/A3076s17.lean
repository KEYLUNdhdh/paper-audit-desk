import Mathlib

set_option autoImplicit false

namespace Audit.A3076s17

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

def UniformEdgeMarginal (f : Scheme) (G : Graph) (e : Finset Nat) : Prop :=
  G.edges.Nonempty ∧ e ∈ G.edges ∧ f.edgeMarginal G e

def IsCouplingStructure (f : Scheme) : Prop :=
  ∀ G e, G.edges.Nonempty → e ∈ G.edges → f.edgeMarginal G e

def Frame (N : BHypergraph) : Graph :=
  { vertices := N.vertices
    edges := N.edges.filter (fun K => K.card = 2) }

def claim_1 : Prop :=
  ∀ N : BHypergraph,
    ∃! f : Scheme,
      IsCouplingStructure f ∧
      f.frame = Frame N ∧
      (∀ G : Graph, ∀ e ∈ G.edges, UniformEdgeMarginal f G e) ∧
      (∀ G : Graph, ∀ A₁ A₂, (A₁, A₂) ∈ N.relations →
        f.conditionallyIndependent G A₁ A₂) ∧
      (∀ A ∈ N.edges, f.restrictionCoupling A)

end Audit.A3076s17
