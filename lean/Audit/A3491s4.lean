import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s4

noncomputable def charFun (N : ℕ) (γ x : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((γ.val * x.val : ℕ) : ℂ)) / (N : ℂ))

def BohrSet (N : ℕ) (Γ : Finset (ZMod N)) (ρ : ZMod N → ℝ) : Set (ZMod N) :=
  {x | ∀ γ ∈ Γ, ‖charFun N γ x - 1‖ < ρ γ}

def scaledFreq (N : ℕ) (c : (ZMod N)ˣ) (Γ : Finset (ZMod N)) : Finset (ZMod N) :=
  Γ.image (fun γ => (c : ZMod N) * γ)

def scaledWidth (N : ℕ) (c : (ZMod N)ˣ) (ρ : ZMod N → ℝ) : ZMod N → ℝ :=
  fun γ => ρ (((c⁻¹ : (ZMod N)ˣ) : ZMod N) * γ)

def claim_1 : Prop :=
  ∀ (N : ℕ) [NeZero N], Nat.Prime N →
  ∀ (Γ : Finset (ZMod N)) (ρ : ZMod N → ℝ),
    (∀ γ ∈ Γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
    ∀ c : (ZMod N)ˣ,
      (fun x => (c : ZMod N) * x) '' BohrSet N Γ ρ
          = BohrSet N (scaledFreq N c Γ) (scaledWidth N c ρ) ∧
      (scaledFreq N c Γ).card = Γ.card ∧
      ∀ lam : ℝ, 0 < lam →
        (fun x => (c : ZMod N) * x) '' BohrSet N Γ (fun γ => lam * ρ γ)
          = BohrSet N (scaledFreq N c Γ)
              (fun γ => lam * scaledWidth N c ρ γ)

end Audit.A3491s4
