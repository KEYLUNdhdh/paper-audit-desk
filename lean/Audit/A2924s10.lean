import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s10

structure Hypergraph (α : Type) [DecidableEq α] where
  vertices : Finset α
  edges : Finset (Finset α)
  edge_subset : ∀ e ∈ edges, e ⊆ vertices

def H_degree {α : Type} [DecidableEq α] (H : Hypergraph α) (v : α) : ℕ :=
  (H.edges.filter fun e => v ∈ e).card

def H_codegree {α : Type} [DecidableEq α] (H : Hypergraph α) (u v : α) : ℕ :=
  (H.edges.filter fun e => u ∈ e ∧ v ∈ e).card

def IsRUniform {α : Type} [DecidableEq α] (H : Hypergraph α) (r : ℕ) : Prop :=
  ∀ e ∈ H.edges, e.card = r

def IsDRegular {α : Type} [DecidableEq α] (H : Hypergraph α) (d : ℕ) : Prop :=
  ∀ v ∈ H.vertices, H_degree H v = d

def IsLittleO (f : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    f m ≤ c * (m : ℝ)

def IsMatching {α : Type} [DecidableEq α] (H : Hypergraph α) (M : Finset (Finset α)) : Prop :=
  M ⊆ H.edges ∧
    ∀ e ∈ M, ∀ g ∈ M, e ≠ g → e ∩ g = ∅

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ r : ℕ, 0 < r →
      ∃ N : ℕ,
        ∀ n : ℕ, N ≤ n →
          ∀ d : ℕ, N ≤ d →
            ∀ (α : Type) [DecidableEq α] (H : Hypergraph α),
              H.vertices.card = n →
              IsRUniform H r →
              IsDRegular H d →
              (∃ f : ℕ → ℝ, IsLittleO f ∧
                ∀ u ∈ H.vertices, ∀ v ∈ H.vertices,
                  (H_codegree H u v : ℝ) ≤ f n) →
              ∃ M : Finset (Finset α), IsMatching H M ∧
                (M.card : ℝ) ≥ (1 - ε) * ((n : ℝ) / (r : ℝ))

end Audit.A2924s10
