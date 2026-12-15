import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s17

def claim_1 : Prop :=
  ∀ (q : ℕ) (e_S : ℝ),
  q ≥ 2 →
  e_S ≥ (2^(24 : ℕ) * q^2 : ℝ)^2 / (64 * q) →
  (1/4 : ℝ) * e_S ≥ (2^(24 : ℕ) * q^2 : ℝ)^2 / (256 * q) ∧
  (2^(24 : ℕ) * q^2 : ℝ)^2 / (256 * q) = (2^40 : ℝ) * q^3

end Audit.A2686s17
