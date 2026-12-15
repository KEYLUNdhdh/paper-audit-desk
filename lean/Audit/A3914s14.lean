import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s14

noncomputable def dfin {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) X

noncomputable def sdist {n : ℕ} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℤ :=
  (dfin (X ⊔ Y) : ℤ) - (dfin (X ⊓ Y) : ℤ)

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
  ∀ C : Set (Submodule (ZMod 2) (Fin n → ZMod 2)),
  ∀ B : Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2),
  ∀ χ : Submodule (ZMod 2) (Fin n → ZMod 2) → ℝ,
  (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) ∈ C →
  (∀ X ∈ C, ∀ Y ∈ C, B X Y ∈ C) →
  (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, B (B X Y) Z = B X (B Y Z)) →
  (∀ X ∈ C, ∀ Y ∈ C, B X Y = B Y X) →
  (∀ X ∈ C, B X ⊥ = X) →
  (∀ X ∈ C, B ⊥ X = X) →
  (∀ X ∈ C, B X X = ⊥) →
  (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, sdist X Y = sdist (B X Z) (B Y Z)) →
  (∀ X ∈ C, ∀ Y ∈ C, (dfin (B X Y) : ℤ) = sdist X Y) →
  (∀ X ∈ C, ∀ Y ∈ C, χ (B X Y) = χ X * χ Y) →
  (∀ X ∈ C, χ X = 1 ∨ χ X = -1) →
  χ ⊥ = 1 →
  (∃ X ∈ C, χ X ≠ 1) →
  (∀ v : Fin n → ZMod 2,
    ∑ X ∈ @Finset.filter (Submodule (ZMod 2) (Fin n → ZMod 2)) (fun X => X ∈ C ∧ v ∈ X ∧ Even (dfin X)) (Classical.decPred _) Finset.univ,
      χ X * (2 : ℝ) ^ (-(dfin X : ℝ) / 2) = 0) →
  ((1 : ℝ) + ∑ X ∈ @Finset.filter (Submodule (ZMod 2) (Fin n → ZMod 2)) (fun X => X ∈ C ∧ X ≠ ⊥ ∧ Even (dfin X)) (Classical.decPred _) Finset.univ,
      χ X * (2 : ℝ) ^ (-(dfin X : ℝ) / 2) = 0) ∧
  (∑ X ∈ @Finset.filter (Submodule (ZMod 2) (Fin n → ZMod 2)) (fun X => X ∈ C ∧ X ≠ ⊥ ∧ Even (dfin X)) (Classical.decPred _) Finset.univ,
      ((2 : ℝ) ^ (dfin X) - 1) * χ X * (2 : ℝ) ^ (-(dfin X : ℝ) / 2) = 0) ∧
  ((1 : ℝ) + ∑ X ∈ @Finset.filter (Submodule (ZMod 2) (Fin n → ZMod 2)) (fun X => X ∈ C ∧ X ≠ ⊥ ∧ Even (dfin X)) (Classical.decPred _) Finset.univ,
      χ X * (2 : ℝ) ^ ((dfin X : ℝ) / 2) = 0)

end Audit.A3914s14
