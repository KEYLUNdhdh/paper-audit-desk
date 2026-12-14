import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s42

/-- From the proof of the lower bound (Theorem 1): the displayed equation (6) in the proof.
    Given sequences s, t indexed by Fin ℓ satisfying the conditions derived from the greedy
    algorithm (t_i ≤ r, s_i ≥ t_i + 1, sum of t_i = k - 1), the sum of s_i is at least
    k - 1 + ⌈(k-1)/r⌉. -/
def claim_1 : Prop :=
  ∀ (k r ℓ : ℕ), 0 < r → 0 < ℓ → 1 ≤ k →
  ∀ (s t : Fin ℓ → ℕ),
    (∀ i, t i ≤ r) →
    (∀ i, t i + 1 ≤ s i) →
    (∑ i, t i = k - 1) →
    (∑ i, s i ≥ (k - 1) + ⌈(k - 1 : ℚ) / r⌉.toNat)

end Audit.A3759s42
