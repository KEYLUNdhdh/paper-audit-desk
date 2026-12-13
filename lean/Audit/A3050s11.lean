import Mathlib

set_option autoImplicit false

namespace Audit.A3050s11

def claim_1 : Prop := ∀ (R : Type) [Ring R] (P : Polynomial R) (d : ℕ), P.degree ≤ (d : WithBot ℕ) → P ≠ 0 → ∃ s : Finset R, s.card ≤ d ∧ ∀ x : R, x ∉ s → Polynomial.eval x P ≠ 0

end Audit.A3050s11
