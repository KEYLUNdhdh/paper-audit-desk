import Mathlib

set_option autoImplicit false

namespace Audit.A3348s25

noncomputable def fallR : ℝ → ℕ → ℝ := fun x k => ∏ i ∈ Finset.range k, (x - (i : ℝ))
noncomputable def binomR : ℝ → ℕ → ℝ := fun x k => fallR x k / ((Nat.factorial k : ℕ) : ℝ)
noncomputable def binomRZ : ℝ → ℤ → ℝ := fun x j => if 0 ≤ j then binomR x j.toNat else 0
def claim_1 : Prop :=
  ∀ (r : ℝ) (k m : ℤ),
    (∑ j ∈ Finset.Icc k m, (-1 : ℝ) ^ j * binomRZ r j) = (-1 : ℝ) ^ m * binomRZ (r - 1) m

end Audit.A3348s25
