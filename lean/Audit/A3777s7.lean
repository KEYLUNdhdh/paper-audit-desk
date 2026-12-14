import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3777s7

def ClassicalC4 {m n : Nat} (E1 : Finset (Fin m × Fin n)) : Prop :=
  ∃ i k : Fin m, ∃ j l : Fin n, i ≠ k ∧ j ≠ l ∧ (i, j) ∈ E1 ∧ (i, l) ∈ E1 ∧ (k, j) ∈ E1 ∧ (k, l) ∈ E1

def Occupied {m n : Nat} (E1 : Finset (Fin m × Fin n)) (E2 : Finset ((Fin m × Fin n) × (Fin m × Fin n))) (i : Fin m) (j : Fin n) : Prop :=
  (i, j) ∈ E1 ∨ ∃ e ∈ E2, e.1 = (i, j) ∨ e.2 = (i, j)

def Simplicity {m n : Nat} (E1 : Finset (Fin m × Fin n)) (E2 : Finset ((Fin m × Fin n) × (Fin m × Fin n))) : Prop :=
  (∀ e ∈ E2, ¬ (e.1.1 = e.2.1 ∧ e.1.2 = e.2.2) ∧ e.1 ∉ E1 ∧ e.2 ∉ E1) ∧
  ∀ e ∈ E2, ∀ e' ∈ E2, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2

def GenCond2 {m n : Nat} (E1 : Finset (Fin m × Fin n)) (E2 : Finset ((Fin m × Fin n) × (Fin m × Fin n))) : Prop :=
  ∃ e ∈ E2, e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧ Occupied E1 E2 e.1.1 e.2.2 ∧ Occupied E1 E2 e.2.1 e.1.2

def GenCond3 {m n : Nat} (E1 : Finset (Fin m × Fin n)) (E2 : Finset ((Fin m × Fin n) × (Fin m × Fin n))) : Prop :=
  ∃ e ∈ E2, ∃ k : Fin m, ∃ l : Fin n,
    k ≠ e.1.1 ∧ k ≠ e.2.1 ∧ l ≠ e.1.2 ∧ l ≠ e.2.2 ∧
    Occupied E1 E2 k l ∧ Occupied E1 E2 k e.1.2 ∧ Occupied E1 E2 k e.2.2 ∧
    Occupied E1 E2 e.1.1 l ∧ Occupied E1 E2 e.2.1 l ∧
    ((e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) →
      (k, l) ≠ (k, e.1.2) ∧ (k, l) ≠ (k, e.2.2) ∧ (k, l) ≠ (e.1.1, l) ∧ (k, l) ≠ (e.2.1, l) ∧
      (k, e.1.2) ≠ (k, e.2.2) ∧ (k, e.1.2) ≠ (e.1.1, l) ∧ (k, e.1.2) ≠ (e.2.1, l) ∧
      (k, e.2.2) ≠ (e.1.1, l) ∧ (k, e.2.2) ≠ (e.2.1, l) ∧ (e.1.1, l) ≠ (e.2.1, l))

def NoGenC4 {m n : Nat} (E1 : Finset (Fin m × Fin n)) (E2 : Finset ((Fin m × Fin n) × (Fin m × Fin n))) : Prop :=
  ¬ ClassicalC4 E1 ∧ ¬ GenCond2 E1 E2 ∧ ¬ GenCond3 E1 E2

noncomputable def ZarankiewiczNumber (m n : Nat) : Nat :=
  sSup {k : Nat | ∃ E1 : Finset (Fin m × Fin n), ¬ ClassicalC4 E1 ∧ k = E1.card}

def LimitedAugmented {m n : Nat} (E1 : Finset (Fin m × Fin n)) (E2 : Finset ((Fin m × Fin n) × (Fin m × Fin n))) : Prop :=
  ¬ ClassicalC4 E1 ∧ Simplicity E1 E2 ∧ NoGenC4 E1 E2 ∧ E1.card = ZarankiewiczNumber m n

noncomputable def LimitedAugZarankiewicz (m n : Nat) : Nat :=
  sSup {k : Nat | ∃ E1 : Finset (Fin m × Fin n), ∃ E2 : Finset ((Fin m × Fin n) × (Fin m × Fin n)), LimitedAugmented E1 E2 ∧ k = E1.card + E2.card}

def claim_1 : Prop :=
  2 ≤ 5 ∧ 5 ≤ 5 ∧ LimitedAugZarankiewicz 5 5 ≥ 14

end Audit.A3777s7
