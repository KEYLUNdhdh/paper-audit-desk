import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s69

def claim_1 : Prop :=
  ∀ (α : Type) [Field α] [DecidableEq α] (p q n k : ℕ) (D : Finset α) (f : Polynomial α),
    p.Prime → CharP α p → q = p → Finset.card D = n → 0 < n →
    1 ≤ k → k ≤ n → f ≠ 0 → f.natDegree < k →
    Finset.card (D.filter (fun a => Polynomial.eval a f = 0)) ≤ k - 1

end Audit.A3348s69
