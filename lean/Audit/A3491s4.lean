import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s4

structure BohrDatum (N : ℕ) (Char : Type) (ev : Char → ZMod N → ℂ) where
  Gamma : Set Char
  rho : Char → ℝ
  rho_range : ∀ γ ∈ Gamma, 0 ≤ rho γ ∧ rho γ ≤ 2
def bohrSet {N : ℕ} {Char : Type} {ev : Char → ZMod N → ℂ} (D : BohrDatum N Char ev) (lam : ℝ) : Set (ZMod N) :=
  {n | ∀ γ ∈ D.Gamma, ‖ev γ n - 1‖ < lam * D.rho γ}
def claim_1 : Prop :=
  ∀ (N : ℕ), Nat.Prime N → ∀ (Char : Type) (ev : Char → ZMod N → ℂ),
    ∀ (dil : (ZMod N)ˣ → Char → Char),
      (∀ (c : (ZMod N)ˣ) (γ : Char) (n : ZMod N), ev (dil c γ) n = ev γ ((c : ZMod N) * n)) →
      ∀ (D : BohrDatum N Char ev) (c : (ZMod N)ˣ),
        ∃ D' : BohrDatum N Char ev, D'.Gamma = dil c '' D.Gamma ∧
          D'.Gamma.ncard = D.Gamma.ncard ∧
          (∀ ψ ∈ D'.Gamma, ∃ γ ∈ D.Gamma, D'.rho ψ = D.rho γ) ∧
          ∀ lam : ℝ, 0 < lam → (fun m => (c : ZMod N) * m) '' bohrSet D lam = bohrSet D' lam

end Audit.A3491s4
