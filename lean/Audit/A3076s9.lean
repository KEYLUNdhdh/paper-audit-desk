import Mathlib

set_option autoImplicit false

namespace Audit.A3076s9

def oneSet {V : Type*} [DecidableEq V] (S : Finset V) : Finset V → ℝ :=
  fun T => if T = S then 1 else 0

def tFun {V : Type*} [DecidableEq V] (A B : Finset V) : Finset V → ℝ :=
  oneSet (A ∪ B) - oneSet A - oneSet B + oneSet (A ∩ B)

def degIn {V : Type*} [DecidableEq V] (E : Finset (Finset V)) (X : Finset V) (v : V) : ℕ :=
  (E.filter (fun e => e ⊆ X ∧ v ∈ e)).card

def hFun {V : Type*} [DecidableEq V] (E : Finset (Finset V)) (X : Finset V) : Finset V → ℝ :=
  fun T => -oneSet X T + ∑ e ∈ E.filter (fun e => e ⊆ X), oneSet e T -
    ∑ v ∈ X, oneSet {v} T * ((degIn E X v : ℝ) - 1)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (Finset V)) (A₁ A₂ : Finset V),
    hFun E (A₁ ∪ A₂) = hFun E A₁ + hFun E A₂ - hFun E (A₁ ∩ A₂) - tFun A₁ A₂

end Audit.A3076s9
