import Mathlib

set_option autoImplicit false

namespace Audit.A3306s12

def claim_1 : Prop :=
  ∀ (W : ℕ → ℤ),
  (∀ n : ℕ, W n = 0 ↔ ¬ (3 ∣ n)) →
  (∀ l : ℕ, l ≥ 1 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N →
    (3^l : ℤ) ∣ (W (9*n) - (-1)^n) ∧
    (3^l : ℤ) ∣ (W (9*n+3) - (-1)^(n+1)) ∧
    (3^l : ℤ) ∣ (W (9*n+6) - (-1)^(n+1) * 8))

end Audit.A3306s12
