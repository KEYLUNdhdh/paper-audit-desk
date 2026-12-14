import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s10

def CycleGraph (k : ℕ) : SimpleGraph (Fin (6 * k + 1)) :=
  SimpleGraph.fromRel fun a b => a.val + 1 = b.val ∨ (a.val = 0 ∧ b.val = 6 * k)

def K2Graph : SimpleGraph (Fin 2) := ⊤

def CartProd {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α × β) :=
  SimpleGraph.fromRel fun x y => (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (x.2 = y.2 ∧ G.Adj x.1 y.1)

def IsDominating {α : Type*} (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ v : α, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

def IsTotalDominating {α : Type*} (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ v : α, ∃ u ∈ S, G.Adj v u

noncomputable def DominationNumber {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset α, IsDominating G S ∧ S.card = n}

noncomputable def TotalDominationNumber {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset α, IsTotalDominating G S ∧ S.card = n}

def claim_1 : Prop :=
  ∀ k : ℕ, k ≥ 1 →
    TotalDominationNumber (CartProd (CycleGraph k) K2Graph) =
      2 * DominationNumber (CycleGraph k) - 1

end Audit.A3461s10
