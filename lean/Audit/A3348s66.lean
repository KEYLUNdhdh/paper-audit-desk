import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s66

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (p q n k : ℕ) [CharP K p]
    (x : Fin n → K) (u : Fin n → K),
    Nat.Prime p → Fintype.card K = q → Function.Injective x →
    0 < n → 1 ≤ k → k ≤ n →
    ∃! P : Polynomial K, Polynomial.natDegree P ≤ n - 1 ∧
      ∀ i : Fin n, Polynomial.eval (x i) P = u i

end Audit.A3348s66
