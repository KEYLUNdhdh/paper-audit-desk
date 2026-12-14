import Mathlib

set_option autoImplicit false

namespace Audit.A3271s35

def claim_1 : Prop :=
  ∀ (m n : ℕ) (k : ℕ)
    (μprev μk ybar μlast ybarLast : Fin n → ℝ)
    (u ulast : Fin n → ℝ)
    (γhat γbar γhatm γbarm Cm Am : ℝ)
    (βm βolsm : Fin m → ℝ),
    k < m →
    ‖u‖ = 1 →
    μk = μprev + γhat • u →
    ybar = μprev + γbar • u →
    γhat < γbar →
    γbar ≠ 0 →
    (μk - μprev = (γhat / γbar) • (ybar - μprev)) ∧
    ‖μk - μprev‖ < ‖ybar - μprev‖ ∧
    μk ≠ ybar ∧
    (γhatm = γbarm → γbarm = Cm / Am →
      γhatm = Cm / Am ∧ μlast = ybarLast ∧ βm = βolsm)

end Audit.A3271s35
