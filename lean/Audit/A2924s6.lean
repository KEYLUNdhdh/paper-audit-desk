import Mathlib

set_option autoImplicit false

namespace Audit.A2924s6

def claim_1 : Prop := ∀ (f : ℝ → ℝ) (a b : ℤ), Antitone f → a ≤ b → (∫ x in (a : ℝ)..(b : ℝ), f x) ≤ (∑ i ∈ Finset.Icc a b, f (i : ℝ)) ∧ (∑ i ∈ Finset.Icc a b, f (i : ℝ)) ≤ (∫ x in ((a - 1 : ℤ) : ℝ)..(b : ℝ), f x)

end Audit.A2924s6
