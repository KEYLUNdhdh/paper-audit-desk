import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s16

noncomputable def Lfun (δ : ℝ) : ℝ :=
  2 + (⌈Real.log δ⁻¹⌉ : ℝ)

def finsetSum {G : Type*} [AddCommGroup G] [DecidableEq G] (s t : Finset G) : Finset G :=
  (s ×ˢ t).image (fun p => p.1 + p.2)

def convCount {G : Type*} [AddCommGroup G] [DecidableEq G] (A1 A2 A3 : Finset G) : ℕ :=
  (((A1 ×ˢ A2) ×ˢ A3).filter (fun p => p.1.1 + p.1.2 = p.2)).card

def translatedInterCard {G : Type*} [AddCommGroup G] [DecidableEq G] (A Bpp : Finset G) (x : G) : ℕ :=
  ((A.image (fun a => a - x)) ∩ Bpp).card

noncomputable def claim_1 : Prop :=
  ∀ (G H : Type*) [AddCommGroup G] [AddCommGroup H] [Fintype G] [DecidableEq G] [DecidableEq H]
    (χ : H → G → ℂ) (B Bv A1 A2 A3 : Finset G) (α1 α2 α3 : ℝ),
    Bv ⊆ B →
    A1 ⊆ Bv →
    A2 ⊆ B →
    A3 ⊆ B →
    α1 = (A1.card : ℝ) / (Bv.card : ℝ) →
    α2 = (A2.card : ℝ) / (B.card : ℝ) →
    α3 = (A3.card : ℝ) / (B.card : ℝ) →
    let α : ℝ := (2 : ℝ)⁻¹ * min (((2 : ℝ) ^ 5)⁻¹) (min α1 (min α2 α3));
    ((finsetSum Bv B \ B).card : ℝ) ≤ ((2 : ℝ) ^ 2)⁻¹ * α * (B.card : ℝ) →
    ((convCount A1 A2 A3 : ℝ) ≥ ((2 : ℝ) ^ 2)⁻¹ * α1 * α2 * α3 * (B.card : ℝ) * (Bv.card : ℝ) ∨
      ∃ Λ : Finset H,
        (Λ.card : ℝ) ≤ (2 : ℝ) ^ 19 * Lfun α * α⁻¹ ∧
        ∀ Bpp : Finset G,
          (∀ x : G, x ∈ Bpp ↔ -x ∈ Bpp) →
          (∀ x : G, x ∈ Bpp → ∀ γ : H, γ ∈ Λ → ‖(1 : ℂ) - χ γ x‖ ≤ (4 * (Λ.card : ℝ))⁻¹) →
          ((finsetSum (finsetSum Bpp Bpp) B \ B).card : ℝ) ≤ ((2 : ℝ) ^ 19)⁻¹ * α * (B.card : ℝ) →
          ((finsetSum Bpp Bv \ Bv).card : ℝ) ≤ ((2 : ℝ) ^ 4)⁻¹ * Real.exp (-((2 : ℝ) ^ 5 * (Lfun α) ^ 2)) * (Bv.card : ℝ) →
          ∃ x : G,
            ((translatedInterCard A2 Bpp x : ℝ) ≥ (1 + ((2 : ℝ) ^ 18)⁻¹) * α2 * (Bpp.card : ℝ) ∨
              (translatedInterCard A3 Bpp x : ℝ) ≥ (1 + ((2 : ℝ) ^ 18)⁻¹) * α3 * (Bpp.card : ℝ)))

end Audit.A3491s16
