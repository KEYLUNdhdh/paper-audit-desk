import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s13

def claim_1 : Prop :=
  ∀ (k n q : Nat) (L : Submodule (ZMod q) (Fin n → ZMod q)),
    0 < k → 0 < n → 0 < q → k * n ^ k < q →
    (1 : Real) - ((n.choose k : Real) * (1 - ∏ i ∈ Finset.Icc 1 k, (1 - (1 : Real) / (q : Real) ^ i))) ≥
    1 - ((n.choose k : Real) * (1 - (1 - (1 : Real) / (q : Real)) ^ k)) ∧
    1 - ((n.choose k : Real) * (1 - (1 - (1 : Real) / (q : Real)) ^ k)) ≥
    1 - (n : Real) ^ k * (k : Real) / (q : Real) ∧
    0 < 1 - (n : Real) ^ k * (k : Real) / (q : Real)

end Audit.A3759s13
