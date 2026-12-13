import Mathlib

set_option autoImplicit false

namespace Audit.A2887s3

def claim_1 : Prop :=
  ∀ (ε : ℝ) (x : ℕ → ℝ),
    Asymptotics.IsBigO Filter.atTop x
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) →
    ∃ y : ℕ → ℝ,
      Asymptotics.IsBigO Filter.atTop y
        (fun n : ℕ => (n : ℝ) ^ (-ε)) ∧
      ∀ n : ℕ, n ≠ 0 →
        (1 + x n / (n : ℝ)) ^ n = Real.exp (x n) * (1 + y n)

end Audit.A2887s3
