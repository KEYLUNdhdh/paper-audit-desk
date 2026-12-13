import Mathlib

set_option autoImplicit false

namespace Audit.A2580s4

def claim_1 : Prop :=
  ∀ (k n : ℕ) (A : Matrix (Fin k) (Fin n) ℂ) (B : Matrix (Fin n) (Fin k) ℂ),
    Matrix.trace (A * B) = Matrix.trace (B * A)

end Audit.A2580s4
