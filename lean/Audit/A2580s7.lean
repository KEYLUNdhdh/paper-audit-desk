import Mathlib

set_option autoImplicit false

namespace Audit.A2580s7

def PositiveSemidefiniteMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.conjTranspose = A ∧
    ∀ x : Fin n → ℂ,
      0 ≤ (dotProduct (star x) (A.mulVec x)).re

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ A B : Matrix (Fin n) (Fin n) ℂ,
    PositiveSemidefiniteMatrix A →
    PositiveSemidefiniteMatrix B →
    0 ≤ (Matrix.trace (A * B)).re

end Audit.A2580s7
