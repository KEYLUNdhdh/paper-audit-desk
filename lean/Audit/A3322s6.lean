import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s6

def claim_1 : Prop :=
  ∀ (Graph : Type) (edim : Graph → ℕ) (F : ℕ → Graph),
  (∀ n, n ≥ 1 → edim (F n) = if n ≤ 3 then n else n - 1)

end Audit.A3322s6
