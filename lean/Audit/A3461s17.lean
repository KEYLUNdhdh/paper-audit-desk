import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s17

noncomputable def totalDomNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, (∀ v : V, ∃ u : V, u ∈ S ∧ G.Adj v u) ∧ S.card = n}

noncomputable def cartProdK2 {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Bool) :=
  SimpleGraph.fromRel (fun (p q : V × Bool) =>
    (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1))

noncomputable def gkRel (k : ℕ) (x y : Fin (5 * k)) : Prop :=
  (x.val / 5 = y.val / 5 ∧
    ((x.val % 5 = 0 ∧ y.val % 5 = 1) ∨
     (x.val % 5 = 1 ∧ y.val % 5 = 3) ∨
     (x.val % 5 = 3 ∧ y.val % 5 = 4) ∨
     (x.val % 5 = 4 ∧ y.val % 5 = 2) ∨
     (x.val % 5 = 2 ∧ y.val % 5 = 0))) ∨
  (x.val % 5 = 4 ∧ y.val = x.val + 1)

noncomputable def gkGraph (k : ℕ) : SimpleGraph (Fin (5 * k)) :=
  SimpleGraph.fromRel (gkRel k)

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → totalDomNumber (cartProdK2 (gkGraph k)) = 3 * k

end Audit.A3461s17
