import Mathlib

set_option autoImplicit false

namespace Audit.A3306s73

def claim_1 : Prop :=
  ∀ t : ℤ → ℤ → ℤ,
    (∀ n : ℤ, 0 < n → (t n 0 : ℚ) = 0) ∧
    (∀ n : ℕ, (t n (n : ℤ) : ℚ) = 1) ∧
    (∀ n k : ℤ,
      n + k % 2 = 1 ∨ k > n ∨ k < 0 → (t n k : ℚ) = 0) ∧
    (∀ n k : ℤ,
      (t n k : ℚ) =
        (t (n - 2) (k - 2) : ℚ) -
          (n - 2) ^ 2 / 4 * (t (n - 2) k : ℚ))

end Audit.A3306s73
