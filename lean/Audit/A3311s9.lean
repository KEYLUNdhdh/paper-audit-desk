import Mathlib

set_option autoImplicit false

namespace Audit.A3311s9

def mu_c (x : ℚ) : ℚ :=
  8 * x ^ 3 + 8 * x ^ 2 + 6 * x + 1

def R_val (x : ℚ) : ℚ :=
  x ^ 6 + 2 * x ^ 5 + 6 * x ^ 4 + 5 * x ^ 3 + 6 * x ^ 2 + 2 * x + 1

def claim_1 : Prop :=
  ∀ x : ℚ, x ≠ 0 →
    x ^ 3 * mu_c ((x ^ 2 + 1) / (2 * x)) = R_val x

end Audit.A3311s9
