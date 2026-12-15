import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s4

def IsIsolating {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v : V, u ∉ S → (∀ s ∈ S, ¬ G.Adj s u) → v ∉ S → (∀ s ∈ S, ¬ G.Adj s v) → u ≠ v → ¬ G.Adj u v

noncomputable def iotaVal {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsIsolating G S ∧ S.card = k}

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), iotaVal G = 0 ↔ G = (⊤ : SimpleGraph (Fin n))ᶜ

end Audit.A3276s4
