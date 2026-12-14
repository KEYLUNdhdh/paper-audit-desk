import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s10

open Classical in
noncomputable def dot3 {N : ℕ} (x y : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, x i * y i
noncomputable def e3 {N : ℕ} (x y : Fin N → ZMod 3) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((dot3 x y).val : ℂ) / 3)
noncomputable def Ahat3 {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, e3 a x
open Classical in
noncomputable def dotFunctional3 {N : ℕ} (h : Fin N → ZMod 3) :
    (Fin N → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
  ∑ i, (h i) • (LinearMap.proj i)
noncomputable def annihilator3 {N : ℕ} (H : Submodule (ZMod 3) (Fin N → ZMod 3)) :
    Submodule (ZMod 3) (Fin N → ZMod 3) :=
  ⨅ h : H, LinearMap.ker (dotFunctional3 (h : Fin N → ZMod 3))
noncomputable def fiberCard3 {N : ℕ} (A : Finset (Fin N → ZMod 3))
    (H : Submodule (ZMod 3) (Fin N → ZMod 3)) (v : Fin N → ZMod 3) : ℕ :=
  Nat.card {a : Fin N → ZMod 3 // a ∈ A ∧ a - v ∈ annihilator3 H}
open Classical in
noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (H V : Submodule (ZMod 3) (Fin N → ZMod 3))
    (A : Finset (Fin N → ZMod 3)),
    Module.finrank (ZMod 3) V = Module.finrank (ZMod 3) H →
    V ⊔ annihilator3 H = ⊤ →
    (∑ h : H, ‖Ahat3 A (h : Fin N → ZMod 3)‖ ^ 2) =
      (Nat.card H : ℝ) / ((3 : ℝ) ^ N) ^ 2 *
        ∑ v : V, (fiberCard3 A H (v : Fin N → ZMod 3) : ℝ) ^ 2 ∧
    (∑ h : H, if h = 0 then 0 else ‖Ahat3 A (h : Fin N → ZMod 3)‖ ^ 2) =
      (Nat.card H : ℝ) / ((3 : ℝ) ^ N) ^ 2 *
        ∑ v : V, ((fiberCard3 A H (v : Fin N → ZMod 3) : ℝ) -
          (A.card : ℝ) / (Nat.card H : ℝ)) ^ 2

end Audit.A3490s10
