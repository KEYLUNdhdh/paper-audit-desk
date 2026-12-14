import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s8

def adjacent (n : ℕ) (E : Finset (Fin n × Fin n))
    (u v : Fin n) : Prop :=
  (u, v) ∈ E ∨ (v, u) ∈ E

def TreeOn (n : ℕ) (E : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ E, (e.2, e.1) ∈ E) ∧
  (∀ e ∈ E, e.1 ≠ e.2) ∧
  E.card = n - 1 ∧
  (∀ u v : Fin n, Relation.ReflTransGen (adjacent n E) u v)

def degree (n : ℕ) (E : Finset (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (E.filter fun e => e.1 = v ∨ e.2 = v).card

def V1 (n : ℕ) (E : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => degree n E v = 1

def V3 (n : ℕ) (E : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => 3 ≤ degree n E v

def claim_1 : Prop :=
  ∀ (n : ℕ) (E : Finset (Fin n × Fin n)),
    2 ≤ n ∧ TreeOn n E →
      (V3 n E).card ≤ (V1 n E).card - 2

end Audit.A3506s8
