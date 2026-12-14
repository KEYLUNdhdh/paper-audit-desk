import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s1

def claim_1 : Prop :=
  ∀ (d : ℕ) (b c a : ℕ → ℕ),
    2 ≤ d →
    (∀ i, i ≤ d → b 0 = c i + a i + b i) →
    b 0 > b 1 ∧
    (∀ i, 1 ≤ i → i + 1 ≤ d - 1 → b (i + 1) ≤ b i) ∧
    0 < b (d - 1) ∧
    c 1 = 1 ∧
    (∀ i, 1 ≤ i → i + 1 ≤ d → c i ≤ c (i + 1)) ∧
    c d ≤ b 0

end Audit.A3528s1
