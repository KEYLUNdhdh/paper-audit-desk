import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s6

structure Graph (α : Type*) [Fintype α] [DecidableEq α] where
  vert : Set α
  edge : Set (α × α)
  v0 : α
  v1 : α
  vz : α
  h0 : v0 ∈ vert
  h1 : v1 ∈ vert
  hz : vz ∈ vert
  hdistinct : v0 ≠ v1 ∧ v0 ≠ vz ∧ v1 ≠ vz

structure Subgraph (α : Type*) [Fintype α] [DecidableEq α]
    (G : Graph α) where
  vert : Set α
  edge : Set (α × α)
  hvert : vert ⊆ G.vert
  hedge : edge ⊆ G.edge
  hedges_in_verts : ∀ e ∈ edge, e.1 ∈ vert ∧ e.2 ∈ vert

def IsInternal (α : Type*) [Fintype α] [DecidableEq α]
    (G : Graph α) (g : Subgraph α G) (v : α) : Prop :=
  v ∈ g.vert ∧ v ≠ G.v0 ∧ v ≠ G.v1 ∧ v ≠ G.vz ∧
    ∀ e ∈ G.edge, e.1 = v ∨ e.2 = v → e ∈ g.edge

noncomputable def InternalVertexCount (α : Type*) [Fintype α]
    [DecidableEq α] (G : Graph α) (g : Subgraph α G) : ℕ :=
  Set.ncard {v | IsInternal α G g v}

noncomputable def EdgeCount (α : Type*) [Fintype α]
    [DecidableEq α] (G : Graph α) (g : Subgraph α G) : ℕ :=
  Set.ncard g.edge

noncomputable def VertexCount (α : Type*) [Fintype α]
    [DecidableEq α] (G : Graph α) (g : Subgraph α G) : ℕ :=
  Set.ncard g.vert

noncomputable def DistinguishedVertexCount (α : Type*) [Fintype α]
    [DecidableEq α] (G : Graph α) (g : Subgraph α G) : ℕ :=
  Set.ncard (g.vert ∩ ({G.v0, G.v1, G.vz} : Set α))

def InfraredCondition (α : Type*) [Fintype α] [DecidableEq α]
    (d : ℝ) (G : Graph α) : Prop :=
  ∀ g : Subgraph α G, (EdgeCount α G g : ℝ) > 0 →
    (d - 2) * (EdgeCount α G g : ℝ) >
      d * (InternalVertexCount α G g : ℝ)

def UltravioletCondition (α : Type*) [Fintype α] [DecidableEq α]
    (d : ℝ) (G : Graph α) : Prop :=
  ∀ g : Subgraph α G, (EdgeCount α G g : ℝ) > 0 →
    (DistinguishedVertexCount α G g : ℝ) ≤ 1 →
    (d - 2) * (EdgeCount α G g : ℝ) <
      d * ((VertexCount α G g : ℝ) - 1)

noncomputable def claim_1 : Prop :=
  ∀ (α : Type*) [Fintype α] [DecidableEq α]
    (d ell : ℝ) (G : Graph α)
    (integralConvergent infraredFinite ultravioletFinite : Prop),
    d = 2 * ell + 2 → d > 2 →
    (integralConvergent ↔ (infraredFinite ∧ ultravioletFinite)) ∧
      (infraredFinite ↔ InfraredCondition α d G) ∧
      (ultravioletFinite ↔ UltravioletCondition α d G)

end Audit.A3410s6
