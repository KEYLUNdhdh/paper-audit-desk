import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s12

noncomputable def nbr {α : Type*} [Fintype α] (r : α → α → Prop) (v : α) : Finset α :=
  @Finset.filter α (fun u => r v u) (fun u => Classical.propDecidable (r v u)) Finset.univ

noncomputable def tauNum {α : Type*} [Fintype α] [DecidableEq α]
    (edges : Finset (Finset α)) : Nat :=
  sInf {n | ∃ T : Finset α, T.card = n ∧ ∀ e ∈ edges, ∃ x ∈ T, x ∈ e}

noncomputable def totalNumRel {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) : Nat :=
  tauNum (Finset.univ.image (nbr r))

def prismRel {α : Type*} (G : SimpleGraph α) : (α × Fin 2) → (α × Fin 2) → Prop :=
  fun p q => (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)

noncomputable def hxEdges {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (Y : Finset (α × Fin 2)) : Finset (Finset (α × Fin 2)) :=
  Y.image (nbr (prismRel G))

def claim_1 : Prop :=
  ∀ (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (G : SimpleGraph α),
    G.Connected →
    2 ≤ Fintype.card α →
    (∃ c : α → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    ∀ X Y : Finset (α × Fin 2),
      X ∪ Y = Finset.univ →
      Disjoint X Y →
      X.Nonempty →
      Y.Nonempty →
      (∀ p q, prismRel G p q → (p ∈ X ∧ q ∈ Y) ∨ (p ∈ Y ∧ q ∈ X)) →
      totalNumRel (prismRel G) = 2 * tauNum (hxEdges G Y)

end Audit.A3461s12
