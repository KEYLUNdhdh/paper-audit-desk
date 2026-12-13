import Mathlib

set_option autoImplicit false

namespace Audit.A2887s1

structure IsometryMap (H F : Type) [NormedAddCommGroup H] [NormedAddCommGroup F]
    [NormedSpace ℂ H] [NormedSpace ℂ F] where
  toLinearMap : H →ₗ[ℂ] F
  norm_preserving : ∀ x : H, ‖toLinearMap x‖ = ‖x‖
  injective : Function.Injective toLinearMap

def rowMass (rows : Nat → ℝ) (d : Nat) : ℝ :=
  ∑ i : Fin d, rows (i.val + 1)

def rowGap (rows : Nat → ℝ) (d : Nat) (i : Fin d) : ℝ :=
  rows (i.val + 1) - rows (i.val + 2)

def claim_1 : Prop :=
  ∀ (η δ : ℝ) (d : Nat),
    η < 2 / 9 →
    δ > 0 →
    ∃ (C tildeC : ℝ),
      C > 0 ∧ tildeC > 0 ∧
      ∀ (n : Nat) (rows : Nat → ℝ) (H F : Type)
        [NormedAddCommGroup H] [NormedAddCommGroup F]
        [NormedSpace ℂ H] [NormedSpace ℂ F]
        (finiteBra : (Nat → Nat → Nat) → H →L[ℂ] ℂ)
        (fockBra : (Nat → Nat → Nat) → F →L[ℂ] ℂ),
        n > 0 →
        rowMass rows d = n →
        rows (d + 1) = 0 →
        (∀ i : Fin d, δ * (n : ℝ) ≤ rowGap rows d i) →
        (n : ℝ) > (C / δ ^ 2) ^ (1 / (1 - 3 * η)) →
        ∃ V : IsometryMap H F,
          V.toLinearMap 0 = 0 ∧
          ∀ m : Nat → Nat → Nat,
            (∑ i : Fin d, ∑ j : Fin d,
              if i < j then m (i.val + 1) (j.val + 1) else 0 : ℝ) ≤
              (n : ℝ) ^ η →
            ∀ x : H,
              fockBra m (V.toLinearMap x) =
                (1 / Real.sqrt
                  (1 + (tildeC * (n : ℝ)) ^ ((9 * η - 2) / 12) /
                    δ ^ (1 / 3))) * finiteBra m x

end Audit.A2887s1
