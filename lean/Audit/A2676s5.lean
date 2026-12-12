import Mathlib

set_option autoImplicit false

namespace Audit.A2676s5

noncomputable def maxTerm (T : ℤ → ℝ) (p : ℤ) : ℝ :=
  sSup { y : ℝ | ∃ k : ℤ, k ≤ p ∧ y = (k : ℝ) * T (p - k) }

def claim_1 : Prop :=
  ∀ (T : ℤ → ℝ) (d e : ℝ), 0 < d → 0 < e →
    (∀ p : ℤ, (0 < p → T p ≤ maxTerm T p + d * (p : ℝ) ^ 2) ∧
      (p = 0 → T p ≤ e)) →
    (∀ p : ℤ, T p ≤ maxTerm T p + d * (p : ℝ) ^ 2) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun p : ℤ => maxTerm T p + d * (p : ℝ) ^ 2)
        (fun p : ℤ => (3 : ℝ) ^ ((p : ℝ) / 3))

end Audit.A2676s5
