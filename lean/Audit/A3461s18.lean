import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s18

noncomputable def gammaDom {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, (∀ v : V, v ∈ S ∨ ∃ u : V, u ∈ S ∧ G.Adj u v) ∧ S.card = n}
def baseAdj (a b : Fin 5) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
def Gk (k : ℕ) : SimpleGraph (Fin k × Fin 5) :=
  SimpleGraph.fromRel fun p q =>
    (p.1 = q.1 ∧ baseAdj p.2 q.2) ∨ (p.1.val + 1 = q.1.val ∧ p.2 = 4 ∧ q.2 = 0)
def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → gammaDom (Gk k) = 2 * k

end Audit.A3461s18
