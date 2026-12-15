import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s93

def coeffMat (p : ℕ) (k : ℕ) (i0 : Fin k) : Matrix (Fin k) (Fin k) (ZMod p) :=
  fun i j => if i = i0 then 1 else if j = i0 then 1 else if j = i then -1 else 0

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) (i0 : Fin k), p ∣ k →
    Matrix.rank (coeffMat p k i0) = k - 1

end Audit.A3348s93
