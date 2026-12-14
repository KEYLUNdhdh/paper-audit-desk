import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s16

noncomputable def Lfun (δ : ℝ) : ℝ := 2 + (⌈Real.log (1 / δ)⌉ : ℝ)

noncomputable def indR {G : Type*} [DecidableEq G] (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0

noncomputable def addSets {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) : Finset G := (A ×ˢ B).image (fun p => p.1 + p.2)

noncomputable def dilTwo {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G := A.image (fun x => 2 • x)

noncomputable def convInner {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A₁ A₂ A₃ : Finset G) : ℝ := ∑ x : G, (∑ y : G, indR A₁ y * indR A₂ (x - y)) * indR A₃ x

noncomputable def hasControl {G : Type*} [AddCommGroup G] (B : Finset G) (Γ : Finset (AddChar G ℂ)) (ε : ℝ) : Prop := ∀ x ∈ B, ∀ γ ∈ Γ, ‖(1 : ℂ) - γ x‖ ≤ ε

noncomputable def isSymmetric {G : Type*} [AddCommGroup G] (B : Finset G) : Prop := ∀ x ∈ B, -x ∈ B

noncomputable def pickSet {G : Type*} (i : ℕ) (A₂ A₃ : Finset G) : Finset G := if i = 2 then A₂ else A₃

noncomputable def pickReal (i : ℕ) (α₂ α₃ : ℝ) : ℝ := if i = 2 then α₂ else α₃

noncomputable def translateSet {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (x : G) : Finset G := A.image (fun a => a - x)

noncomputable def claim_1 : Prop :=
  ∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G],
    ∀ (B' B A₁ A₂ A₃ : Finset G) (α₁ α₂ α₃ : ℝ),
      B' ⊆ B →
      A₁ ⊆ B' →
      A₂ ⊆ B →
      A₃ ⊆ B →
      α₁ = (A₁.card : ℝ) / (B'.card : ℝ) →
      α₂ = (A₂.card : ℝ) / (B.card : ℝ) →
      α₃ = (A₃.card : ℝ) / (B.card : ℝ) →
      let α : ℝ := (2 : ℝ)⁻¹ * min ((2 : ℝ)⁻¹ ^ 5) (min α₁ (min α₂ α₃));
      ((addSets B' B) \ B).card ≤ (2 : ℝ)⁻¹ ^ 2 * α * (B.card : ℝ) →
      convInner A₁ A₂ A₃ ≥ (2 : ℝ)⁻¹ ^ 2 * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) ∨
      ∃ Λ : Finset (AddChar G ℂ),
        let d : ℕ := Λ.card;
        (d : ℝ) ≤ (2 : ℝ) ^ 19 * Lfun α * α⁻¹ ∧
        ∀ B'' : Finset G,
          isSymmetric B'' →
          hasControl B'' Λ (((4 : ℝ) * (d : ℝ))⁻¹) →
          ((addSets (dilTwo B'') B) \ B).card ≤ (2 : ℝ)⁻¹ ^ 19 * α * (B.card : ℝ) →
          ((addSets B'' B') \ B').card ≤ (2 : ℝ)⁻¹ ^ 4 * Real.exp (-(2 : ℝ) ^ 5 * (Lfun α) ^ 2) * (B'.card : ℝ) →
          ∃ x : G, ∃ i ∈ ({2, 3} : Finset ℕ),
            ((translateSet (pickSet i A₂ A₃) x) ∩ B'').card ≥ (1 + (2 : ℝ)⁻¹ ^ 18) * pickReal i α₂ α₃ * (B''.card : ℝ)

end Audit.A3491s16
