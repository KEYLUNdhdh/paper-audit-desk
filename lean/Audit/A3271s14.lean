import Mathlib

set_option autoImplicit false

namespace Audit.A3271s14

open scoped Matrix
def claim_1 : Prop :=
  ∀ (m n : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) (d : Fin m → ℝ) (C : ℝ) (dplus : ℝ)
    (A1 A0 A2 : Finset (Fin m)),
    let A10 : Finset (Fin m) := A1 ∪ A0
    A2 = A10ᶜ →
    let Sfun : ℝ → ℝ := fun γ => ‖y - X *ᵥ (β + γ • d)‖ ^ 2
    let Tfun : ℝ → ℝ := fun γ => ∑ j : Fin m, |β j + γ * d j|
    let R : ℝ := -deriv Sfun 0 / deriv Tfun 0
    let Lval : ℝ := ‖dplus⁻¹ • (X *ᵥ d)‖
    R ≤ 2 * C ∧
    (R = 2 * C → ∀ j ∈ A2, d j = 0) ∧
    (R = 2 * C → ∀ γ : ℝ,
      (Sfun γ - Sfun 0) = -2 * C * (Tfun γ - Tfun 0) +
        Lval ^ 2 * (Tfun γ - Tfun 0) ^ 2)

end Audit.A3271s14
