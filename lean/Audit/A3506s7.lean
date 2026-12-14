import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s7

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

def claim_1 : Prop :=
  ∀ (n : ℕ) (E : Finset (Fin n × Fin n)),
    1 ≤ n ∧ TreeOn n E →
      (2 * n - 2 = 2 * E.card ∧
        2 * E.card = ∑ v : Fin n, degree n E v)

end Audit.A3506s7
