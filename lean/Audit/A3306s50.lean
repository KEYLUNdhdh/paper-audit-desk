import Mathlib

set_option autoImplicit false

namespace Audit.A3306s50

def claim_1 : Prop := ∀ (Wle Wge : ℕ → ℕ → ℚ) (n m : ℕ), 1 ≤ m → ((Wle n m = 0 ∧ Wge n m = 0) ↔ ¬ (3 ∣ n))

end Audit.A3306s50
