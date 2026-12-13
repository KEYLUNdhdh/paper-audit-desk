import Mathlib

set_option autoImplicit false

namespace Audit.A2686s14

def claim_1 : Prop :=
  ∀ (q : ℕ) (M : Finset ℕ) (vM : ℝ), 2 ≤ q →
    let m : ℝ := (2 ^ 24 : ℝ) * (q ^ 2)
    let lower : ℝ := (1 / 2) * ((q - 1) * m - ((q ^ 3) + 1))
    let middle : ℝ := (q - 1) * m / Real.sqrt 8
    vM ≥ lower ∧
    lower ≥ middle ∧
    (M.card : ℝ) * Real.sqrt (2 * m) ≥ vM ∧
    (M.card : ℝ) ≥ (q : ℝ) * Real.sqrt m / 8

end Audit.A2686s14
