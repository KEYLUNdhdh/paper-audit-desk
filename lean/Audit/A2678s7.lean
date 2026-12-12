import Mathlib

set_option autoImplicit false

namespace Audit.A2678s7

open scoped ComplexOrder

def claim_1 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    Matrix.PosSemidef A → Matrix.PosSemidef B → 0 ≤ Matrix.trace (A * B)

end Audit.A2678s7
