import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s3

noncomputable def sdim6 {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) ↥X
noncomputable def sdist6 {n : ℕ} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℤ :=
  (sdim6 X : ℤ) + (sdim6 Y : ℤ) - 2 * (sdim6 (X ⊓ Y) : ℤ)
def IsLinearCode6 {n : ℕ} (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))) (op : Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  C.Nonempty ∧ ⊥ ∈ C ∧ (∀ X ∈ C, ∀ Y ∈ C, op X Y ∈ C) ∧ (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, op (op X Y) Z = op X (op Y Z)) ∧ (∀ X ∈ C, ∀ Y ∈ C, op X Y = op Y X) ∧ (∀ X ∈ C, op X ⊥ = X) ∧ (∀ X ∈ C, op X X = ⊥) ∧ (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, sdist6 X Y = sdist6 (op X Z) (op Y Z))
noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))) (op : Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2)), IsLinearCode6 C op → ∀ X ∈ C, ∀ Y ∈ C, (sdim6 (op X Y) : ℤ) = sdist6 X Y

end Audit.A3914s3
