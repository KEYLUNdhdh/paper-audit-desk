import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s8

noncomputable def claim_1 : Prop :=
  ∀ (S : ℝ → ℝ) (η : ℝ),
  η ≥ 0 →
  ∀ (chain_length : ℝ),
  chain_length ≤ 1 + S η

end Audit.A3492s8
