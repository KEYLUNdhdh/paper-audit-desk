import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s4

noncomputable def OneBoundedMultiplicative (f : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, ‖f n‖ ≤ 1) ∧ f 1 = 1 ∧
    ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n

noncomputable def PretentiousDistSq (f : ℕ → ℂ) (X t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime,
    (1 - (f p * starRingEnd ℂ
      (Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)

noncomputable def Mfun (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  ⨅ t : {t : ℝ // |t| ≤ X}, PretentiousDistSq f X t.1

noncomputable def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℕ → ℂ, OneBoundedMultiplicative f →
    ∀ X h : ℝ, 10 ≤ h → h ≤ X →
      (1 / X) * ∫ x in X..2 * X,
          ‖(h : ℂ)⁻¹ * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
        C * (Real.exp (-Mfun f X) * Mfun f X +
          (Real.log (Real.log h)) ^ 2 / (Real.log h) ^ 2 +
          1 / (Real.log X) ^ ((1 : ℝ) / 50))

end Audit.A3408s4
