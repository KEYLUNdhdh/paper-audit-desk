import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s10

noncomputable def dimSub {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) X
noncomputable def distZ {n : ℕ} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℤ :=
  (dimSub (X ⊔ Y) : ℤ) - (dimSub (X ⊓ Y) : ℤ)
noncomputable def powNegHalf (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(k : ℝ) / 2)
noncomputable def gramM {n : ℕ} (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))) :
    Matrix {X // X ∈ C} {X // X ∈ C} ℝ :=
  fun X Y => (2 : ℝ) ^ (-(distZ X.1 Y.1 : ℝ) / 2)
noncomputable def muChi {n : ℕ} (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (χ : {X // X ∈ C} → ℝ) : ℝ :=
  ∑ Z : {X // X ∈ C}, powNegHalf (dimSub Z.1) * χ Z
noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (h0 : (0 : Submodule (ZMod 2) (Fin n → ZMod 2)) ∈ C)
    (op : {X // X ∈ C} → {X // X ∈ C} → {X // X ∈ C}),
    (∀ X Y Z : {X // X ∈ C}, op (op X Y) Z = op X (op Y Z)) →
    (∀ X Y : {X // X ∈ C}, op X Y = op Y X) →
    (∀ X : {X // X ∈ C}, op X ⟨0, h0⟩ = X) →
    (∀ X : {X // X ∈ C}, op X X = ⟨0, h0⟩) →
    (∀ X Y Z : {X // X ∈ C}, distZ X.1 Y.1 = distZ (op X Z).1 (op Y Z).1) →
    (∀ X Y : {X // X ∈ C}, (dimSub (op X Y).1 : ℤ) = distZ X.1 Y.1) →
    ∀ χ : {X // X ∈ C} → ℝ,
      (∀ X Y : {X // X ∈ C}, χ (op X Y) = χ X * χ Y) →
      (∀ X : {X // X ∈ C}, χ X = 1 ∨ χ X = -1) →
      (gramM C).mulVec (fun X => χ X) = (muChi C χ) • (fun X => χ X) ∧
      ((gramM C).det ≠ 0 ↔
        ∀ ψ : {X // X ∈ C} → ℝ,
          (∀ X Y : {X // X ∈ C}, ψ (op X Y) = ψ X * ψ Y) →
          (∀ X : {X // X ∈ C}, ψ X = 1 ∨ ψ X = -1) → muChi C ψ ≠ 0)

end Audit.A3914s10
