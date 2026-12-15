import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2866s4

def IsMaximalClique {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  G.IsClique (S : Set V) ∧ ∀ T : Finset V, G.IsClique (T : Set V) → S ⊆ T → T ⊆ S

def HasDegeneracy {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  (∀ S : Finset V, S.Nonempty → ∃ v : V, v ∈ S ∧ {w : V | w ∈ S ∧ G.Adj v w}.ncard ≤ d) ∧
  (∀ d' : ℕ, d' < d → ¬ ∀ S : Finset V, S.Nonempty → ∃ v : V, v ∈ S ∧ {w : V | w ∈ S ∧ G.Adj v w}.ncard ≤ d')

def IsDegeneracyOrdering {V : Type*} {n : ℕ} (G : SimpleGraph V) (d : ℕ) (e : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, {j : Fin n | i < j ∧ G.Adj (e i) (e j)}.ncard ≤ d

noncomputable def bronKerboschDegeneracyOutput {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) (e : Fin n ≃ V) : List (Finset V) := by
  classical
  exact (List.finRange n).flatMap fun i =>
    (Finset.univ : Finset (Finset V)).toList.filter fun S =>
      e i ∈ S ∧ (∀ j : Fin n, j < i → e j ∉ S) ∧ IsMaximalClique G S

def claim_1 : Prop :=
  ∀ (n d : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V = n → HasDegeneracy G d →
    ∀ e : Fin n ≃ V, IsDegeneracyOrdering G d e →
      let L := bronKerboschDegeneracyOutput G e
      L.Nodup ∧ ∀ S : Finset V, S ∈ L ↔ IsMaximalClique G S

end Audit.A2866s4
