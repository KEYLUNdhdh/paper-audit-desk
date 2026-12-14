import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s1

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (m : ℕ),
  p > 3 → Odd p → 0 < m →
  let q : ℕ := p ^ m
  (q % 3 = 2 →
    ∀ (K : Type*) (_ : Field K) (_ : Fintype K) (_ : CharP K p),
    Fintype.card K = q →
    ¬ ∃ y : K, y ≠ 0 ∧ y ^ 2 = (-3 : K)) ∧
  (q % 3 ≠ 2 →
    ∀ (K : Type*) (_ : Field K) (_ : Fintype K) (_ : CharP K p),
    Fintype.card K = q →
    ∃ y : K, y ≠ 0 ∧ y ^ 2 = (-3 : K))

end Audit.A3394s1
