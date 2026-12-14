import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2900s1

def claim_1 : Prop :=
  ∀ (K : ℝ) (n : ℕ), 1 ≤ n →
  ∃ (C : ℝ), ∀ (f : (Fin n → ℝ) → (Fin n → ℝ)),
  (∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖ + K) →
  (∀ R : ℝ, ∃ S : ℝ, ∀ x : Fin n → ℝ, ‖x‖ ≥ S → ‖f x‖ ≥ R) →
  ∀ y : Fin n → ℝ, ∃ x : Fin n → ℝ, ‖y - f x‖ ≤ C

end Audit.A2900s1
