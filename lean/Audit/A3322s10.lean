import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s10

def claim_1 : Prop :=
  ∀ (Graph : Type) (edim dim : Graph → ℕ) (W : ℕ → Graph),
  (∀ n, n ≥ 1 → edim (W n) = if n ≤ 4 then n else n - 1) →
  (∀ n, n ≥ 1 → dim (W n) = if n = 3 ∨ n = 6 then 3 else if n = 4 ∨ n = 5 then 2 else (2 * n + 2) / 5) →
  edim (W 6) > 2 * dim (W 6)

end Audit.A3322s10
