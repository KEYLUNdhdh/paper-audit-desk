import Mathlib

set_option autoImplicit false

namespace Audit.A3311s7

noncomputable def stepSet23 : Finset (ℤ × ℤ) :=
  {(-1, 0), (0, 1), (1, 0), (1, -1), (0, -1)}

noncomputable def characteristicPolynomial23
    (steps : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ steps, x ^ (p.1 : Int) * y ^ (p.2 : Int)

def claim_1 : Prop :=
  stepSet23 = {(-1, 0), (0, 1), (1, 0), (1, -1), (0, -1)} ∧
    ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      characteristicPolynomial23 stepSet23 x y =
        x⁻¹ + y⁻¹ + x + y + x / y

end Audit.A3311s7
