import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s2

def piCount (r : ℕ) : ℕ :=
  (Finset.filter Nat.Prime (Finset.range (r + 1))).card

def IsRSCode (E : Type) [Field E] (n k : ℕ) (C : Set (Fin n → E)) : Prop :=
  ∃ Ω : Fin n → E,
    Function.Injective Ω ∧
    ∀ v : Fin n → E,
      v ∈ C ↔ ∃ f : Polynomial E,
        f.degree < (k : WithBot ℕ) ∧ ∀ i : Fin n, v i = Polynomial.eval (Ω i) f

def HasNontrivialOptimalRepairScheme (E : Type) [Field E] (n k l : ℕ)
    (C : Set (Fin n → E)) (i : Fin n) : Prop :=
  ∃ d b : ℕ,
    k < d ∧ d ≤ n - 1 ∧ b * (d + 1 - k) = d * l ∧
    ∀ R : Finset (Fin n),
      i ∉ R → R.card = d →
      ∃ g : (Fin n → E) → E,
        (∀ c : Fin n → E, c ∈ C → g c = c i) ∧
        ∀ c c' : Fin n → E,
          (∀ j : Fin n, j ∈ R → c j = c' j) → g c = g c'

def claim_1 : Prop :=
  ∀ n k : ℕ,
    0 < n → 0 < k → k ≤ n →
    ∃ (E : Type) (_ : Field E) (l : ℕ) (C : Set (Fin n → E)),
      IsRSCode E n k C ∧
      ∃ S : Finset (Fin n),
        S.card = piCount (n - k) ∧
        ∀ i : Fin n, i ∈ S → HasNontrivialOptimalRepairScheme E n k l C i

end Audit.A3416s2
