import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s23

open Filter Complex

noncomputable def Gamma1 (z : ℂ) : ℂ :=
  Complex.Gamma z * Complex.Gamma (1 - z) / Complex.Gamma 1

noncomputable def term24a (n : ℕ) (z : ℂ) : ℂ :=
  ((n : ℂ) * ((Nat.factorial (n - 1) : ℂ)) ^ 2) /
    ((∏ k ∈ Finset.range n, (k : ℂ) + z) *
      (∏ k ∈ Finset.Icc 1 n, (k : ℂ) - z))

noncomputable def term24b (n : ℕ) (z : ℂ) : ℂ :=
  (((Nat.factorial (n - 1) : ℂ)) ^ 2) /
    (z * ∏ k ∈ Finset.Icc 1 (n - 1), ((k : ℂ)) ^ 2 - z ^ 2)

noncomputable def term24c (n : ℕ) (z : ℂ) : ℂ :=
  1 / ∏ k ∈ Finset.Icc 1 (n - 1), (1 - (z / (k : ℂ)) ^ 2)

def claim_1 : Prop :=
  ∀ z : ℂ, (∀ k : ℤ, z ≠ (k : ℂ)) →
    (Gamma1 z = Filter.lim (Filter.map (fun n : ℕ => term24a n z) Filter.atTop)) ∧
    (Gamma1 z = Filter.lim (Filter.map (fun n : ℕ => term24b n z) Filter.atTop)) ∧
    (Gamma1 z = (1 / z) * Filter.lim (Filter.map (fun n : ℕ => term24c n z) Filter.atTop)) ∧
    (Gamma1 z = (1 / z) * ∏' n : ℕ, (1 - z ^ 2 / (((n : ℂ) + 1) ^ 2))⁻¹) ∧
    (Gamma1 z = Complex.Gamma z * Complex.Gamma (1 - z) / Complex.Gamma 1) ∧
    (Gamma1 z = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))

end Audit.A3331s23
