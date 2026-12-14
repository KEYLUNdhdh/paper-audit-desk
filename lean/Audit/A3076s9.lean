import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s9

def indicator_set {V : Type*} [DecidableEq (Finset V)] (S : Finset V) : Finset V → ℝ :=
  fun T => if T = S then 1 else 0

def t_pair {V : Type*} [DecidableEq (Finset V)] [DecidableEq V] (A B : Finset V) : Finset V → ℝ :=
  indicator_set (A ∪ B) - indicator_set A - indicator_set B + indicator_set (A ∩ B)

def induced_edges {V : Type*} [DecidableEq V] (E : Finset (Finset V)) (X : Finset V) : Finset (Finset V) :=
  E.filter (fun e => e ⊆ X)

def vertex_deg_in {V : Type*} [DecidableEq V] (E : Finset (Finset V)) (X : Finset V) (v : V) : ℕ :=
  Finset.card ((induced_edges E X).filter (fun e => v ∈ e))

noncomputable def h_H {V : Type*} [DecidableEq V] [DecidableEq (Finset V)]
    (E : Finset (Finset V)) (X : Finset V) : Finset V → ℝ :=
  - indicator_set X +
  Finset.sum (induced_edges E X) (fun e => indicator_set e) -
  Finset.sum X (fun v => ((vertex_deg_in E X v : ℝ) - 1) • indicator_set {v})

def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] [DecidableEq (Finset V)]
    (E : Finset (Finset V))
    (A₁ A₂ : Finset V),
    h_H E (A₁ ∪ A₂) = h_H E A₁ + h_H E A₂ - h_H E (A₁ ∩ A₂) - t_pair A₁ A₂

end Audit.A3076s9
