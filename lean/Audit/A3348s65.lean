import Mathlib

set_option autoImplicit false

namespace Audit.A3348s65

def averageNumber : ℚ :=
  (Nat.choose 124 5 : ℚ) / 128

def claim_1 : Prop :=
  |averageNumber - 1758985| < 1

end Audit.A3348s65
