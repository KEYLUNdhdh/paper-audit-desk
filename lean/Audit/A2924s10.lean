import Mathlib

set_option autoImplicit false

namespace Audit.A2924s10

structure Hypergraph where
  Vertex : Type
  inst : DecidableEq Vertex
  vertices : Finset Vertex
  edges : List (Finset Vertex)

instance hypergraphVertexDecidableEq (H : Hypergraph) : DecidableEq H.Vertex := H.inst

def edgeDegree (H : Hypergraph) (v : H.Vertex) : Nat :=
  (H.edges.filter fun e => Multiset.count v e.1 > 0).length

def edgeCodegree (H : Hypergraph) (u v : H.Vertex) : Nat :=
  (H.edges.filter fun e =>
    Multiset.count u e.1 > 0 ∧ Multiset.count v e.1 > 0).length

def edgesDisjoint (H : Hypergraph) (e f : Finset H.Vertex) : Prop :=
  ∀ v : H.Vertex, v ∈ e → v ∉ f

def Hypergraph.IsWellFormed (H : Hypergraph) (r d n : ℕ) : Prop :=
  H.vertices.card = n ∧
  (∀ e ∈ H.edges, e.card = r) ∧
  (∀ e ∈ H.edges, ∀ v ∈ e, v ∈ H.vertices) ∧
  (∀ v ∈ H.vertices, edgeDegree H v = d)

def IsMatching (H : Hypergraph) (M : List (Finset H.Vertex)) : Prop :=
  M.Nodup ∧
  (∀ e ∈ M, e ∈ H.edges) ∧
  List.Pairwise (fun e f => edgesDisjoint H e f) M

def HasMatchingAtLeast (H : Hypergraph) (x : ℝ) : Prop :=
  ∃ M : List (Finset H.Vertex),
    IsMatching H M ∧ (M.length : ℝ) ≥ x

def IsLittleO (f : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (f n : ℝ) ≤ c * (n : ℝ)

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ r : ℕ, 0 < r →
      ∃ N D : ℕ, ∀ n d : ℕ, N ≤ n → D ≤ d →
        ∀ H : Hypergraph, Hypergraph.IsWellFormed H r d n →
          (∃ f : ℕ → ℕ, IsLittleO f ∧
            ∀ u v : H.Vertex, u ∈ H.vertices → v ∈ H.vertices →
              u ≠ v → edgeCodegree H u v ≤ f n) →
          HasMatchingAtLeast H ((1 - ε) * (n : ℝ) / (r : ℝ))

end Audit.A2924s10
