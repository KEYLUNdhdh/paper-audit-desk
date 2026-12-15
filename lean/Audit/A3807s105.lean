import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s105

def claim_1 : Prop :=
  ∀ (QuantumExists : ℕ → ℕ → ℕ → Prop),
    ¬ QuantumExists 7 0 4 ∧
    ¬ QuantumExists 15 4 5 ∧
    ¬ QuantumExists 15 7 4 ∧
    ¬ QuantumExists 16 8 4 ∧
    ¬ QuantumExists 19 3 3 ∧
    ¬ QuantumExists 22 14 4 ∧
    ¬ QuantumExists 25 0 10

end Audit.A3807s105
