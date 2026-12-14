import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s17

noncomputable def indR {G : Type} [DecidableEq G] (B : Finset G) : G → ℝ :=
  fun x => if x ∈ B then 1 else 0

noncomputable def Lfun (δ : ℝ) : ℝ :=
  2 + (⌈Real.log (1 / δ)⌉₊ : ℝ)

def isBohr {G : Type} [AddCommGroup G] [Fintype G] (S : Finset G) : Prop :=
  ∃ Γ : Finset (AddChar G ℂ), S = Finset.univ.filter (fun x => ∀ γ ∈ Γ, γ x = 1)

noncomputable def innerConvR {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A₁ A₂ A₃ : Finset G) : ℝ :=
  ∑ x, (∑ y, indR A₁ y * indR A₂ (x - y)) * indR A₃ x

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (q n : ℕ)
    (rk : Finset G → ℕ),
    (∃ p k : ℕ, Nat.Prime p ∧ q = p ^ k ∧ Odd q) →
    Fintype.card G = q ^ n →
    (∀ S : Finset G, isBohr S → (S.card : ℝ) * (q : ℝ) ^ (rk S) = (Fintype.card G : ℝ)) →
    ∀ (B A₁ A₂ A₃ : Finset G) (α₁ α₂ α₃ α : ℝ),
      isBohr B →
      A₁ ⊆ B → A₂ ⊆ B → A₃ ⊆ B →
      α₁ = (A₁.card : ℝ) / (B.card : ℝ) →
      α₂ = (A₂.card : ℝ) / (B.card : ℝ) →
      α₃ = (A₃.card : ℝ) / (B.card : ℝ) →
      α = min α₁ (min α₂ α₃) →
      (∃ C : ℝ, 0 < C ∧ C * (α₁ * α₂ * α₃ * (B.card : ℝ) ^ 2) ≤ innerConvR A₁ A₂ A₃) ∨
      (∃ B' : Finset G, isBohr B' ∧ B' ⊆ B ∧
        (∃ C : ℝ, 0 ≤ C ∧ (rk B' : ℝ) ≤ (rk B : ℝ) + C * (Lfun α * α⁻¹)) ∧
        ∃ x : G, ∃ c : ℝ, 0 < c ∧
          (((A₂.image (fun y => y - x)) ∩ B').card ≥ (1 + c) * α₂ * (B'.card : ℝ) ∨
           ((A₃.image (fun y => y - x)) ∩ B').card ≥ (1 + c) * α₃ * (B'.card : ℝ)))

end Audit.A3491s17
