import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s11

noncomputable def harmK (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, (1 : ℝ) / ((i : ℝ) + 1)
noncomputable def claim_1 : Prop :=
  ∀ (k : ℕ) (ε : ℝ) (ℓ1 ℓ2 : ℝ → ℝ → ℝ) (crPM : (ℝ → ℝ → ℝ) → ℝ → ℝ),
    (∀ a b : ℝ, ℓ2 a b = |a - b|) →
    crPM ℓ1 ε ≤ min (2 + 2 * ((14 * ε) ^ ((1 : ℝ) / 3))) (4 * harmK k)

end Audit.A3492s11
