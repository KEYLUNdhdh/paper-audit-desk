import Mathlib

set_option autoImplicit false

namespace Audit.A2573s22

def claim_1 : Prop :=
  ∃ cubeSize : Fin (10 ^ 6) → ℕ,
  ∃ cubeTime : Fin (10 ^ 6) → ℝ,
  ∃ conquerTime : Fin (10 ^ 6) → ℝ,
  ∃ valTime : Fin (10 ^ 6) → ℝ,
    (∃ i, cubeSize i = 12) ∧
    (∀ i, 12 ≤ cubeSize i) ∧
    (∃ i, cubeSize i = 49) ∧
    (∀ i, cubeSize i ≤ 49) ∧
    ((∑ i, cubeTime i) / (10 ^ 6 : ℝ) = 78.87) ∧
    ((∑ i, conquerTime i) / (10 ^ 6 : ℝ) = 47.52) ∧
    ((∑ i, valTime i) / (10 ^ 6 : ℝ) = 60.62)

end Audit.A2573s22
