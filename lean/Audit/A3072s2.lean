import Mathlib

set_option autoImplicit false

namespace Audit.A3072s2

def claim_1 : Prop :=
  (∀ a b k_i : ℤ,
    (0 ≤ k_i ∧
      k_i ≤ 1 ∧
      (1 : ℤ) ∣ k_i * b ∧
      a - 2 * b = -k_i * b) →
      ((a - 2 * b = 0 ∨ a - 2 * b = -b) ∧
        (a = 2 * b ∨ a = b))) ∧
  (∃ a b k_i : ℤ,
    0 ≤ k_i ∧
      k_i ≤ 1 ∧
      (1 : ℤ) ∣ k_i * b ∧
      a - 2 * b = -k_i * b ∧
      a - 2 * b = 0) ∧
  (∃ a b k_i : ℤ,
    0 ≤ k_i ∧
      k_i ≤ 1 ∧
      (1 : ℤ) ∣ k_i * b ∧
      a - 2 * b = -k_i * b ∧
      a - 2 * b = -b)

end Audit.A3072s2
