import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s11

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
open Classical in
noncomputable def AhatHv3 {N : ℕ} (A : Finset (Fin N → ZMod 3))
    (H : Submodule (ZMod 3) (Fin N → ZMod 3)) (v w : Fin N → ZMod 3) : ℂ :=
  ((Nat.card H : ℂ) / (3 : ℂ) ^ N) *
    ∑ a ∈ A.filter (fun a => a - v ∈ annihilator3 H), e3 (a - v) w
open Classical in
noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (H K V W : Submodule (ZMod 3) (Fin N → ZMod 3))
    (A : Finset (Fin N → ZMod 3)),
    H ≤ K →
    V ≤ W →
    Module.finrank (ZMod 3) V = Module.finrank (ZMod 3) H →
    Module.finrank (ZMod 3) W = Module.finrank (ZMod 3) K →
    V ⊔ annihilator3 H = ⊤ →
    W ⊔ annihilator3 K = ⊤ →
    (∑ k : K, if k = 0 then 0 else ‖Ahat3 A (k : Fin N → ZMod 3)‖ ^ 2) =
      (∑ h : H, if h = 0 then 0 else ‖Ahat3 A (h : Fin N → ZMod 3)‖ ^ 2) +
      (1 / (Nat.card H : ℝ)) * ∑ v : V,
        ∑ k : K ⧸ (H.comap K.subtype),
          if k = 0 then 0 else
            ‖AhatHv3 A H (v : Fin N → ZMod 3)
              ((Quotient.out k : K) : Fin N → ZMod 3)‖ ^ 2

end Audit.A3490s11
