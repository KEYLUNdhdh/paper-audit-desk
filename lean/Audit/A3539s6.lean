import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3539s6

def vpNat (p n : ℕ) : ℕ := n.factorization p

def claim_1 : Prop := ∀ (p : ℕ) (a : ℤ) (k : ℕ), Nat.Prime p → 2 ≤ a → 0 < k → p = 2 → Odd a → ((Odd k → vpNat 2 (a ^ k - 1).natAbs = vpNat 2 (a - 1).natAbs) ∧ (Even k → vpNat 2 (a ^ k - 1).natAbs = vpNat 2 (a ^ 2 - 1).natAbs + vpNat 2 k - 1))

end Audit.A3539s6
