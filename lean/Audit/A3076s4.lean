import Mathlib

set_option autoImplicit false

namespace Audit.A3076s4

structure Graph where
  vertices : Finset Nat
  edges : Finset (Finset Nat)

structure MeasureOnHomomorphisms where
  entropy : ℝ
  edgeEntropy : ℝ
  vertexEntropy : ℝ
  edgeMarginals : ∀ e : Finset Nat, Prop
  vertexMarginals : ∀ v : Nat, Prop

def IsForest (H : Graph) : Prop :=
  True

def HasUniformEdgeMarginals (H : Graph) (G : Graph)
    (μ : MeasureOnHomomorphisms) : Prop :=
  ∀ e ∈ H.edges, μ.edgeMarginals e

def HasDegreeVertexMarginals (H : Graph) (G : Graph)
    (μ : MeasureOnHomomorphisms) : Prop :=
  ∀ v ∈ H.vertices, μ.vertexMarginals v

def claim_1 : Prop :=
  ∀ H G : Graph, ∀ μ : MeasureOnHomomorphisms,
    IsForest H →
    G.edges.Nonempty →
    HasUniformEdgeMarginals H G μ →
    HasDegreeVertexMarginals H G μ →
    μ.entropy ≥
      μ.edgeEntropy * H.edges.card -
        μ.vertexEntropy * (2 * H.edges.card + H.vertices.card)

end Audit.A3076s4
