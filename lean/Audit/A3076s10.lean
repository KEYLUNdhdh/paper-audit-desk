import Mathlib

set_option autoImplicit false

namespace Audit.A3076s10

def ind {V : Type} [DecidableEq V] (S : Finset V) : Finset V → ℝ :=
  fun T => if T = S then 1 else 0

def tFun {V : Type} [DecidableEq V] (A B : Finset V) : Finset V → ℝ :=
  ind (A ∪ B) - ind A - ind B + ind (A ∩ B)

def degIn {V : Type} [DecidableEq V] (E : Finset (Finset V)) (X : Finset V) (v : V) : ℕ :=
  (E.filter (fun e => e ⊆ X ∧ v ∈ e)).card

def hFun {V : Type} [DecidableEq V] (E : Finset (Finset V)) (X : Finset V) : Finset V → ℝ :=
  - ind X + (∑ e ∈ E.filter (fun e => e ⊆ X), ind e)
    - ∑ v ∈ X, ((degIn E X v : ℝ) - 1) • ind ({v} : Finset V)

def graphFromEdges {V : Type} [DecidableEq V] (E : Finset (Finset V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ({u, v} : Finset V) ∈ E
  symm := by
    constructor
    intro a b h
    refine ⟨Ne.symm h.1, ?_⟩
    have heq : ({b, a} : Finset V) = ({a, b} : Finset V) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq]
    exact h.2
  loopless := by
    constructor
    intro a h
    exact h.1 rfl

def inQ {V : Type} [Fintype V] [DecidableEq V] (y : Finset V → ℝ) : Prop :=
  ∃ c : ℝ, ∃ p : Finset V → ℝ, ∃ q : Finset V → Finset V → ℝ,
    (∀ A, 0 ≤ p A) ∧ (∀ A B, 0 ≤ q A B) ∧
    y = fun T => c * ind ∅ T + (∑ A, p A * ind A T)
      + ∑ A, ∑ B, q A B * tFun A B T

def isForestPaper {V : Type} [DecidableEq V] (E : Finset (Finset V)) : Prop :=
  ∀ u : V, ∀ p : (graphFromEdges E).Walk u u, ¬ p.IsCycle

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
    (∀ e ∈ E, e.card = 2) →
    isForestPaper E →
    inQ (- hFun E Finset.univ)

end Audit.A3076s10
