import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s6

noncomputable def dimX5 {n : Nat} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : Nat :=
  Module.finrank (ZMod 2) ↥X
noncomputable def dist5 {n : Nat} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℝ :=
  (dimX5 X : ℝ) + (dimX5 Y : ℝ) - 2 * (dimX5 (X ⊓ Y) : ℝ)
noncomputable def M5 {n : Nat} (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))) :
    Matrix C C ℝ :=
  fun X Y => (2 : ℝ) ^ (-(dist5 X.1 Y.1 / 2))
noncomputable def claim_1 : Prop :=
  ∀ (n : Nat) (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (op : Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2) →
      Submodule (ZMod 2) (Fin n → ZMod 2)),
    (∀ X ∈ C, ∀ Y ∈ C, op X Y ∈ C) →
    (∀ X ∈ C, ∀ Y ∈ C, (dimX5 (op X Y) : ℝ) = dist5 X Y) →
    ∀ X : C, ∀ Y : C,
      M5 C X Y = (2 : ℝ) ^ (-(dist5 X.1 Y.1 / 2)) ∧
      M5 C X Y = (2 : ℝ) ^ (-((dimX5 (op X.1 Y.1) : ℝ) / 2))

end Audit.A3914s6
