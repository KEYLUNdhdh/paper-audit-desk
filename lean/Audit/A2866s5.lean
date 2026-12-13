import Mathlib

set_option autoImplicit false

namespace Audit.A2866s5

noncomputable def maxTerm (T : ℤ → ℝ) (p : ℤ) : ℝ :=
  sSup {x : ℝ | ∃ k : ℤ, k ≤ p ∧ x = (k : ℝ) * T (p - k)}

def claim_1 : Prop :=
  ∀ (T : ℤ → ℝ) (d e : ℝ), 0 < d → 0 < e →
    (∀ p : ℤ, 0 < p → T p ≤ maxTerm T p + d * (p : ℝ) ^ 2) →
    T 0 ≤ e →
    (∀ p : ℤ, T p ≤ maxTerm T p + d * (p : ℝ) ^ 2) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => T (n : ℤ))
      (fun n : ℕ => (3 : ℝ) ^ ((n : ℝ) / 3))

end Audit.A2866s5
