import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s11

noncomputable def harmonicNumber (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i

def claim_1 : Prop :=
  ∀ (n k : ℕ) (ε : ℝ) (crPM_l1 : ℕ → ℕ → ℝ → ℝ),
    0 ≤ ε →
    crPM_l1 n k ε ≤
      min (2 + 2 * (14 * ε) ^ ((1 : ℝ) / 3)) (4 * harmonicNumber k)

end Audit.A3492s11
