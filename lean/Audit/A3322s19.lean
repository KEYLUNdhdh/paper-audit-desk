import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s19

def isEdgeMetricGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ (a₁ b₁ a₂ b₂ : V),
    G.Adj a₁ b₁ → G.Adj a₂ b₂ →
    ¬((a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂)) →
    ∃ w ∈ S, min (G.dist a₁ w) (G.dist b₁ w) ≠ min (G.dist a₂ w) (G.dist b₂ w)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hconn : G.Connected) (n : ℕ) (hord : Fintype.card V = n)
    (u v : V) (hu_ne_v : u ≠ v)
    (hu_deg : ∀ w : V, w ≠ u → G.Adj u w)
    (hv_deg : ∀ w : V, w ≠ v → G.Adj v w),
    (∃ (S : Finset V), S.card = n - 1 ∧ isEdgeMetricGenerator G S) ∧
    (∀ (S : Finset V), isEdgeMetricGenerator G S → n - 1 ≤ S.card)

end Audit.A3322s19
