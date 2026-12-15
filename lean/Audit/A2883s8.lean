import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s8

def claim_1 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
  (∀ i j : Fin n, A i j * A j i = if i = j then 1 else 0) →
  Real.sqrt (n : ℝ) ≤ (A.rank : ℝ)

end Audit.A2883s8
