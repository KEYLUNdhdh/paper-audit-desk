import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s6

def claim_1 : Prop :=
  ∀ (QuantumExists PureCode AssociatedContainsWeight1 : ℕ → ℕ → ℕ → Prop) (n k d : ℕ),
    QuantumExists n k d →
    AssociatedContainsWeight1 n k d →
    (k > 0 → QuantumExists (n+1) k d) ∧
    (PureCode n k d → n ≥ 2 → QuantumExists (n-1) (k+1) (d-1)) ∧
    ((k > 1 ∨ (k = 1 ∧ PureCode n k d)) → QuantumExists n (k-1) d) ∧
    (n ≥ 2 → QuantumExists (n-1) k (d-1)) ∧
    (n ≥ 2 → AssociatedContainsWeight1 n k d → QuantumExists (n-1) k d)

end Audit.A3807s6
