import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s25

noncomputable def fallingFactorial (x : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (x - (i : ℝ))
noncomputable def genBinom (x : ℝ) (k : ℕ) : ℝ :=
  fallingFactorial x k / (k.factorial : ℝ)
def claim_1 : Prop :=
  ∀ (k m : ℤ) (r : ℝ), 0 ≤ m →
    (∑ j ∈ Finset.filter (fun j : ℤ => 0 ≤ j) (Finset.Icc 0 m),
      (-1 : ℝ) ^ j.toNat * genBinom r j.toNat) =
    (-1 : ℝ) ^ m.toNat * genBinom (r - 1) m.toNat

end Audit.A3348s25
