import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s1

def claim_1 : Prop :=
  ∀ (Graph : Type) (edim dim : Graph → ℕ) (P : ℕ → Graph) (C : ℕ → Graph) (K : ℕ → Graph),
  (∀ n, n ≥ 2 → edim (P n) = 1) →
  (∀ n, n ≥ 2 → dim (P n) = 1) →
  (∀ n, n ≥ 2 → edim (C n) = 2) →
  (∀ n, n ≥ 2 → dim (C n) = 2) →
  (∀ n, n ≥ 2 → edim (K n) = n - 1) →
  (∀ n, n ≥ 2 → dim (K n) = n - 1) →
  (∀ n, n ≥ 2 → edim (P n) = 1 ∧ dim (P n) = 1 ∧ edim (C n) = 2 ∧ dim (C n) = 2 ∧ edim (K n) = n - 1 ∧ dim (K n) = n - 1) ∧
  (∀ G : Graph, edim G = 1 ↔ ∃ n, n ≥ 2 ∧ G = P n)

end Audit.A3322s1
