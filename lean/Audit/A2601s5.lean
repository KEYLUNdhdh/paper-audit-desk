import Mathlib

set_option autoImplicit false

namespace Audit.A2601s5

def psiSet (B : ℝ) : Set ℕ := {b | (Nat.totient b : ℝ) ≤ B}

def zeroSet (B : ℝ) : Set ℚ :=
  {q | ∃ a b : ℕ, b ∈ psiSet B ∧ 1 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧ q = (a : ℚ) / (b : ℚ)}

noncomputable def cardFB (B : ℝ) : ℕ := (zeroSet B).ncard

noncomputable def fFun (r : ℚ) (s : ℕ) (B : ℝ) (X : ℝ) : ℝ :=
  ((X + 2 * (r : ℝ) + 1) / X) ^ (cardFB B) * ((X + (r : ℝ)) / (X + (r : ℝ) + 1)) ^ (s + 1)

def claim_1 : Prop :=
  ∃ Cabs : ℝ, ∀ r : ℚ, ∀ s : ℕ, ∀ B : ℝ,
    0 < r →
    Odd s →
    0 < s →
    0 < B →
    Cabs < (s : ℝ) →
    Cabs < B →
    10 * (2 * (r : ℝ) + 1) * B ^ 2 ≤ (s : ℝ) →
    ∃! x0 : ℝ,
      0 < x0 ∧
      fFun r s B x0 = 1 ∧
      (∀ x : ℝ, 0 < x → x < x0 → 1 < fFun r s B x) ∧
      (∀ x : ℝ, x0 < x → fFun r s B x < 1) ∧
      x0 < (r : ℝ) * ((r : ℝ) + 1) * (cardFB B : ℝ) /
        ((s : ℝ) + 1 - (2 * (r : ℝ) + 1) * (cardFB B : ℝ))

end Audit.A2601s5
