import Mathlib

set_option autoImplicit false

namespace Audit.A2708s20

noncomputable def claim_1 : Prop :=
  ∀ (ell n : ℕ) (alphaTilde : ℝ),
    ell ≥ 2 ∧
    n > 0 ∧
    0 < alphaTilde ∧
    alphaTilde ≤ 1 ∧
    let beta : ℝ := alphaTilde / (ell : ℝ) ^ 2
    ∀ q : ℝ,
      0 ≤ q ∧
      q ≤ (Nat.choose ell 2 : ℝ) * alphaTilde ^ (ell - 1) * beta →
      q < alphaTilde ^ ell / 2

end Audit.A2708s20
