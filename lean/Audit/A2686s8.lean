import Mathlib

set_option autoImplicit false

namespace Audit.A2686s8

def claim_1 : Prop :=
  ∀ n : Nat, 0 < n → ∃ q : Nat, Nat.Prime q ∧ n < q ∧ q < 2 * n

end Audit.A2686s8
