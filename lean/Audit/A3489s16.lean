import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s16

def claim_1 : Prop :=
  ∀ (n : ℕ) (s_a s_b u : ℤ),
    n ≥ 1 →
    (s_a = 1 ∨ s_a = -1) →
    (s_b = 1 ∨ s_b = -1) →
    ((s_a = s_b ∧ Even n → (-(n : ℤ) ≤ u ∧ u ≤ (n : ℤ) ∧ u ≡ -(n : ℤ) [ZMOD 4])) ∧
     (s_a = s_b ∧ Odd n → (-((n : ℤ) - 2) ≤ u ∧ u ≤ (n : ℤ) ∧ u ≡ -((n : ℤ) - 2) [ZMOD 4])) ∧
     (s_a ≠ s_b ∧ Even n → (-((n : ℤ) - 2) ≤ u ∧ u ≤ ((n : ℤ) - 2) ∧ u ≡ -((n : ℤ) - 2) [ZMOD 4])) ∧
     (s_a ≠ s_b ∧ Odd n → (-(n : ℤ) ≤ u ∧ u ≤ ((n : ℤ) - 2) ∧ u ≡ -(n : ℤ) [ZMOD 4])))

end Audit.A3489s16
