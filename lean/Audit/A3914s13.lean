import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s13

open Classical

noncomputable def subDim {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) X

noncomputable def subDist {n : ℕ} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℤ :=
  (subDim X : ℤ) + (subDim Y : ℤ) - 2 * (subDim (X ⊓ Y) : ℤ)

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))),
      ∀ (boxsum : Submodule (ZMod 2) (Fin n → ZMod 2) →
          Submodule (ZMod 2) (Fin n → ZMod 2) →
          Submodule (ZMod 2) (Fin n → ZMod 2)),
        (0 ∈ C) →
        (∀ X ∈ C, ∀ Y ∈ C, boxsum X Y ∈ C) →
        (∀ X ∈ C, ∀ Y ∈ C, boxsum X Y = boxsum Y X) →
        (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C,
          boxsum (boxsum X Y) Z = boxsum X (boxsum Y Z)) →
        (∀ X ∈ C, boxsum X 0 = X) →
        (∀ X ∈ C, boxsum X X = 0) →
        (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C,
          subDist X Y = subDist (boxsum X Z) (boxsum Y Z)) →
        ∀ (χ : Submodule (ZMod 2) (Fin n → ZMod 2) → ℤ),
          (∀ X ∈ C, χ X = 1 ∨ χ X = -1) →
          (∀ X ∈ C, ∀ Y ∈ C, χ (boxsum X Y) = χ X * χ Y) →
          (∃ X ∈ C, χ X ≠ 1) →
          (∀ v : Fin n → ZMod 2,
            ∑ X ∈ C.filter (fun X => v ∈ X),
              (χ X : ℝ) * (2 : ℝ) ^ (-(subDim X : ℝ) / 2) = 0) →
          ∀ v : Fin n → ZMod 2,
            ∑ X ∈ C.filter (fun X => v ∈ X ∧ Even (subDim X)),
              (χ X : ℝ) * (2 : ℝ) ^ (-(subDim X : ℝ) / 2) = 0

end Audit.A3914s13
