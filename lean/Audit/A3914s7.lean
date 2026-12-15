import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s7

noncomputable def dimX6 {n : Nat} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : Nat :=
  Module.finrank (ZMod 2) ↥X
noncomputable def dist6 {n : Nat} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℝ :=
  (dimX6 X : ℝ) + (dimX6 Y : ℝ) - 2 * (dimX6 (X ⊓ Y) : ℝ)
noncomputable def M6 {n : Nat} (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))) :
    Matrix C C ℝ :=
  fun X Y => (2 : ℝ) ^ (-(dist6 X.1 Y.1 / 2))
noncomputable def claim_1 : Prop :=
  ∀ (n : Nat) (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (op : Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2) →
      Submodule (ZMod 2) (Fin n → ZMod 2)),
    ⊥ ∈ C →
    (∀ X ∈ C, ∀ Y ∈ C, op X Y ∈ C) →
    (∀ X ∈ C, op X X = ⊥) →
    (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, dist6 X Y = dist6 (op X Z) (op Y Z)) →
    (∀ X ∈ C, ∀ Y ∈ C, (dimX6 (op X Y) : ℝ) = dist6 X Y) →
    Matrix.det (M6 C) ≠ 0 →
    C.card ≤ 2 ^ n

end Audit.A3914s7
