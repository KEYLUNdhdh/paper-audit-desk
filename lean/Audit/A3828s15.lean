import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s15

def claim_1 : Prop :=
  ∀ (C Ck I : ℝ) (n k : ℕ),
    n ≠ 0 →
    Ck = I / (n : ℝ) →
    Ck < C

end Audit.A3828s15
