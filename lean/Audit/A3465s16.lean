import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s16

noncomputable def RightHandSide (c m d : ℝ) : ℝ :=
  c * d * m - d * (d - 1) / 2

def claim_1 : Prop :=
  ∀ (k : ℕ) (xi beta epsilon : ℝ) (m : ℕ) (d : ℝ),
    k ≥ 3 ∧
    0 < xi ∧ xi < 1 / 10 ∧
    0 < beta ∧
    0 < epsilon ∧
    epsilon < beta ∧
    epsilon < beta ^ 2 ∧
    d ≥ (1 / (k + 2 : ℝ) - beta - Real.sqrt epsilon) * (m : ℝ) →
      RightHandSide
          ((k + 1 + 0.5 * xi) / (k + 2 : ℝ) - Real.sqrt epsilon)
          (m : ℝ) d ≥
        RightHandSide
          ((k + 1 + 0.5 * xi) / (k + 2 : ℝ) - Real.sqrt epsilon)
          (m : ℝ)
          ((1 / (k + 2 : ℝ) - beta - Real.sqrt epsilon) * (m : ℝ))

end Audit.A3465s16
