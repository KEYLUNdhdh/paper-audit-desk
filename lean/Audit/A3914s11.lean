import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s11

noncomputable def subDim (n : ℕ) (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) X

noncomputable def subDist (n : ℕ) (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) (X ⊔ Y : Submodule (ZMod 2) (Fin n → ZMod 2))
    - Module.finrank (ZMod 2) (X ⊓ Y : Submodule (ZMod 2) (Fin n → ZMod 2))

noncomputable def indVec (n : ℕ) (X : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) → ℝ :=
  Set.indicator (X : Set (Fin n → ZMod 2)) (fun _ => (1 : ℝ))

noncomputable def gramMat (n : ℕ) (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))) :
    Matrix (↑C) (↑C) ℝ :=
  fun X Y => (2 : ℝ) ^ (-((subDist n X Y : ℝ)) / 2)

def claim_1 : Prop :=
  ∀ (n : ℕ) (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (boxsum : Submodule (ZMod 2) (Fin n → ZMod 2) →
      Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2)),
    (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) ∈ C →
    (∀ X ∈ C, ∀ Y ∈ C, boxsum X Y ∈ C) →
    (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, boxsum (boxsum X Y) Z = boxsum X (boxsum Y Z)) →
    (∀ X ∈ C, ∀ Y ∈ C, boxsum X Y = boxsum Y X) →
    (∀ X ∈ C, boxsum X ⊥ = X) →
    (∀ X ∈ C, boxsum X X = ⊥) →
    (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C,
      subDist n (boxsum X Z) (boxsum Y Z) = subDist n X Y) →
    ¬ Function.Injective (gramMat n C).mulVec →
    ∃ χ : Submodule (ZMod 2) (Fin n → ZMod 2) → ℝ,
      (∀ X ∈ C, ∀ Y ∈ C, χ (boxsum X Y) = χ X * χ Y) ∧
      χ ⊥ = 1 ∧
      (∃ X ∈ C, χ X ≠ 1) ∧
      (∑ X ∈ C, (χ X * (2 : ℝ) ^ (-((subDim n X : ℝ)) / 2)) • indVec n X) = 0

end Audit.A3914s11
