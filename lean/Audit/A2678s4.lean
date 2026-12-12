import Mathlib

set_option autoImplicit false

namespace Audit.A2678s4

def claim_1 : Prop :=
  ∀ (k n : ℕ) (A : Matrix (Fin k) (Fin n) ℂ) (B : Matrix (Fin n) (Fin k) ℂ),
    (A * B).trace = (B * A).trace

end Audit.A2678s4
