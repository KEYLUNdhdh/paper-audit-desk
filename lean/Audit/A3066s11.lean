import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s11

def commonDenominator (A : Matrix (Fin 4) (Fin 4) ℚ) (D : ℕ) : Prop :=
  0 < D ∧ ∃ N : Matrix (Fin 4) (Fin 4) ℤ,
    ∀ i j, A i j = (N i j : ℚ) / (D : ℚ)

def claim_1 : Prop :=
  ∀ (h₁ h₂ : ℝ → ℝ)
    (mu₁ mu₂ : ℝ)
    (fp₁ fp₂ fn₁ fn₂ : ℝ)
    (deltaCal deltaCost : ℝ)
    (cost₁ cost₂ : Fin 2 → ℝ)
    (calibrationGap₁ calibrationGap₂ : ℝ)
    (A : Matrix (Fin 4) (Fin 4) ℚ)
    (D : ℕ)
    (M : ℚ),
    0 < mu₁ ∧ 0 < mu₂ ∧
    mu₁ ≤ 1 ∧ mu₂ ≤ 1 ∧
    calibrationGap₁ ≤ deltaCal ∧
    calibrationGap₂ ≤ deltaCal ∧
    |cost₁ 0 - cost₁ 1| ≤ deltaCost ∧
    |cost₂ 0 - cost₂ 1| ≤ deltaCost ∧
    cost₁ ≠ cost₂ ∧
    commonDenominator A D ∧
    (∀ i j, A i j ≤ M) ∧
    0 ≤ M ∧
    ∃ L : ℝ,
      0 ≤ L ∧
      (∀ t : Fin 2,
        (if t = 0 then fp₁ else fp₂) ≤
          L * max (2 * deltaCal / (1 - mu₁))
            (max (2 * deltaCal / (1 - mu₂)) deltaCost)) ∧
      (∀ t : Fin 2,
        (if t = 0 then fn₁ else fn₂) ≤
          L * max (2 * deltaCal / (1 - mu₁))
            (max (2 * deltaCal / (1 - mu₂)) deltaCost))

end Audit.A3066s11
