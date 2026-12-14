import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s7

noncomputable def Lfun (δ : ℝ) : ℝ :=
  2 + (⌈Real.log δ⁻¹⌉ : ℝ)

def fourier {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℂ) (γ : AddChar G ℂ) : ℂ :=
  ∑ x : G, f x * γ x

def indC {G : Type} [DecidableEq G] (S : Finset G) : G → ℂ :=
  fun x => if x ∈ S then 1 else 0

def sumFinset {G : Type} [AddCommGroup G] [DecidableEq G] (S T : Finset G) : Finset G :=
  (S ×ˢ T).image (fun p => p.1 + p.2)

def hasControl {G : Type} [AddCommGroup G] [DecidableEq G] (B : Finset G) (Γ : Finset (AddChar G ℂ)) (ε : ℝ) : Prop :=
  ∀ x ∈ B, ∀ γ ∈ Γ, ‖(1 : ℂ) - γ x‖ ≤ ε

noncomputable def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (AddChar G ℂ)] [DecidableEq (AddChar G ℂ)]
    (B B' A : Finset G) (α τ ν : ℝ) (f : G → ℝ),
    A ⊆ B →
    (∀ x : G, x ∉ B' → f x = 0) →
    (∀ x ∈ B', -1 ≤ f x ∧ f x ≤ 1) →
    α = (A.card : ℝ) / (B.card : ℝ) →
    τ = (∑ x : G, |f x|) / (B.card : ℝ) →
    (∑ γ : AddChar G ℂ, ‖fourier (fun x : G => (f x : ℂ)) γ‖ *
      ‖fourier (fun x : G => indC A x - (α : ℂ) * indC B x) γ‖ ^ 2)
      = ν * α * (∑ x : G, |f x|) * (A.card : ℝ) * (Fintype.card G : ℝ) →
    ∃ Λ : Finset (AddChar G ℂ),
      (Λ.card : ℝ) ≤ (2 : ℝ) ^ 16 * Lfun τ * (ν * α)⁻¹ ∧
      ∀ B'' : Finset G,
        B''.image Neg.neg = B'' →
        hasControl B'' Λ ((4 * (Λ.card : ℝ))⁻¹) →
        (((sumFinset (sumFinset B'' B'') B) \ B).card : ℝ)
          ≤ (2 : ℝ) ^ (-17 : ℤ) * ν * α * (B.card : ℝ) →
        (((sumFinset B'' B') \ B').card : ℝ)
          ≤ (2 : ℝ) ^ (-4 : ℤ) * Real.exp (-((2 : ℝ) ^ 4 * Lfun τ * Lfun (ν * α))) * (B'.card : ℝ) →
        ∃ x : G,
          (1 + (2 : ℝ) ^ (-16 : ℤ) * ν) * α * (B''.card : ℝ)
            ≤ (((A.image fun a : G => a - x) ∩ B'').card : ℝ)

end Audit.A3491s7
