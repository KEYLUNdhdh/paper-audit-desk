import Mathlib

set_option autoImplicit false

namespace Audit.A3348s24

noncomputable def fallR : ℝ → ℕ → ℝ := fun x k => ∏ i ∈ Finset.range k, (x - (i : ℝ))
noncomputable def binomR : ℝ → ℕ → ℝ := fun x k => fallR x k / ((Nat.factorial k : ℕ) : ℝ)
def claim_1 : Prop :=
  ∀ (F : Type) (_ : Field F) (_ : Fintype F) (p q k : ℕ) (_ : CharP F p),
    Nat.Prime p → Fintype.card F = q →
    ((((p = 2 ∧ (k = 2 ∨ k = 4)) ∨ q ≤ 9) →
      (q : ℝ) - 1 ≥ 0 ∧
      binomR ((q : ℝ) - 1) (k - 1) ≥ ((q : ℝ) - 1) * binomR ((q : ℝ) / (p : ℝ) - 1) (k / p - 1)) ∧
     binomR ((q : ℝ) - 1) (k - 1) =
       ∑ i ∈ Finset.range (q / p), binomR ((q : ℝ) / (p : ℝ) - 1) i * binomR ((q : ℝ) - (q : ℝ) / (p : ℝ)) (k - 1 - i))

end Audit.A3348s24
