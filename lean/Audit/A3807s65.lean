import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s65

def claim_1 : Prop :=
  ∀ (α : Type*) [Field α] [Fintype α] [CharP α 2],
  Fintype.card α = 4 →
  ∀ (ω : α), ω ≠ 0 → ω ≠ 1 →
  ∀ (u : α), ω * (ω * u + ω ^ 2 * u ^ 2) + ω ^ 2 * (ω * u + ω ^ 2 * u ^ 2) = u

end Audit.A3807s65
