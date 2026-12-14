import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s3

def claim_1 : Prop :=
  ∀ (n : ℕ) (q : ℕ) (E : Matrix (Fin n) (Fin n) ℂ),
    Nat.Prime q →
    E ^ q = 1 →
    IsIntegral ℤ ((Matrix.trace E) ^ q / (q : ℂ) - (n : ℂ)) ∧
    (∃ (m : ℤ), (Matrix.trace E : ℂ) = (m : ℂ) → (m : ZMod q) = ((n : ℕ) : ZMod q))

end Audit.A3458s3
