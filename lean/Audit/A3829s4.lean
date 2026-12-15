import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s4

def claim_1 : Prop :=
  ∀ {S A : Type*} [Fintype S] [Fintype A]
    (gamma Rmax alpha : ℝ) (r : S → A → ℝ)
    (pi beh nu : S → A → ℝ) (k : ℕ)
    (Vnu Vexact : S → ℝ)
    (Qnu QexactK : S → A → ℝ),
    0 < gamma → gamma < 1 → 0 ≤ Rmax → 0 < alpha → 0 < k →
    (∀ s a, |r s a| ≤ Rmax) →
    (∀ s, Vnu s = ∑ a : A, pi s a * Qnu s a) →
    (∀ s, Vexact s = ∑ a : A, pi s a * QexactK s a) →
    ((∀ s, Vnu s ≤ Vexact s) → (∀ s a, nu s a = beh s a))

end Audit.A3829s4
