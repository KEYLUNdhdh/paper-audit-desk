import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s4

noncomputable def roundEps (ε : ℝ) (z : ℂ) : ℂ :=
  (round (z.re / ε ^ 2) : ℂ) * (ε ^ 2 : ℂ) +
    Complex.I * ((round (z.im / ε ^ 2) : ℂ) * (ε ^ 2 : ℂ))
noncomputable def primeSetH (ε : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (ε ^ 2 * (H : ℝ)) + 1)).filter
    (fun p => Nat.Prime p ∧ ε ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ ε ^ 2 * (H : ℝ))
noncomputable def prodPH (ε : ℝ) (H : ℕ) : ℕ :=
  ∏ p ∈ primeSetH ε H, p
noncomputable def coeffCP (g1 g2 : ℕ → ℂ) (p : ℕ) : ℂ :=
  (starRingEnd ℂ) (g1 p) * (starRingEnd ℂ) (g2 p)
noncomputable def funcF (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (g1 g2 : ℕ → ℂ)
    (x : ℕ → ℕ → ℂ) (y : Fin (prodPH ε H)) : ℂ :=
  ∑ p ∈ primeSetH ε H, coeffCP g1 g2 p *
    ∑ j ∈ Finset.Icc 1 H,
      if 1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
          Int.ModEq ((a : ℤ) * (p : ℤ)) ((a : ℤ) * (y.val : ℤ) + (j : ℤ))
            ((p : ℤ) * b)
        then x 1 j * x 2 (Int.toNat ((j : ℤ) + (p : ℤ) * h))
        else 0
def claim_1 : Prop :=
  ∀ (a : ℕ) (b h : ℤ) (ε : ℝ) (H Hm Hp : ℕ) (g1 g2 : ℕ → ℂ)
      (xreal ωreal : ℝ) (A : ℝ),
    a ≠ 0 → h ≠ 0 → 0 < ε → 1 < Hm → Hm ≤ H → H ≤ Hp →
    (∀ n : ℕ, ‖g1 n‖ = 1) → (∀ n : ℕ, ‖g2 n‖ = 1) →
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g1 (m * n) = g1 m * g1 n) →
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g2 (m * n) = g2 m * g2 n) →
    1 ≤ ωreal → ωreal ≤ xreal → A ≤ ωreal →
    ∀ x : ℕ → ℕ → ℂ,
      (∃ n : ℕ, xreal / ωreal < (n : ℝ) ∧ (n : ℝ) ≤ xreal ∧
        ∀ i j : ℕ, (i = 1 ∨ i = 2) → 1 ≤ j → j ≤ H →
          x i j = roundEps ε ((if i = 1 then g1 else g2) (a * n + j))) →
      ((Finset.univ.filter (fun y : Fin (prodPH ε H) =>
          ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) ≤
            ‖funcF a b h ε H g1 g2 x y -
              ((prodPH ε H : ℝ)⁻¹ *
                ∑ y' : Fin (prodPH ε H), funcF a b h ε H g1 g2 x y')‖)).card : ℝ) ≤
        Real.exp (-(ε ^ 7 * (H : ℝ) / Real.log (H : ℝ))) * (prodPH ε H : ℝ)

end Audit.A3478s4
