import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s9

noncomputable def dot3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, a i * x i

noncomputable def eVal (t : ZMod 3) : ℂ :=
  if t = 0 then 1
  else if t = 1 then (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I
  else (-1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I

noncomputable def hatA {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, eVal (dot3 a x)

noncomputable def claim_1 : Prop :=
  ∀ {N : ℕ} (A : Finset (Fin N → ZMod 3)),
    (∑ x : Fin N → ZMod 3, ‖hatA A x‖ ^ 2) = (3 : ℝ) ^ (-(N : ℤ)) * (A.card : ℝ)

end Audit.A3490s9
