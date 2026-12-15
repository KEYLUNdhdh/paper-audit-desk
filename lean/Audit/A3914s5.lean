import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s5

noncomputable def dimX4 {n : Nat} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : Nat :=
  Module.finrank (ZMod 2) ↥X
noncomputable def indX4 {n : Nat} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) → ℝ :=
  Set.indicator (X : Set (Fin n → ZMod 2)) (fun _ => 1)
noncomputable def uX4 {n : Nat} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) → ℝ :=
  fun v => (2 : ℝ) ^ (-((dimX4 X : ℝ) / 2)) * indX4 X v
noncomputable def dist4 {n : Nat} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℝ :=
  (dimX4 X : ℝ) + (dimX4 Y : ℝ) - 2 * (dimX4 (X ⊓ Y) : ℝ)
noncomputable def claim_1 : Prop :=
  ∀ (n : Nat) (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)),
    X ∈ C → Y ∈ C →
    (∀ Z ∈ C, uX4 Z = fun v => (2 : ℝ) ^ (-((dimX4 Z : ℝ) / 2)) * indX4 Z v) ∧
    (∑ v : Fin n → ZMod 2, uX4 X v * uX4 Y v) =
      (2 : ℝ) ^ (-(((dimX4 X : ℝ) + (dimX4 Y : ℝ)) / 2)) *
        (2 : ℝ) ^ (dimX4 (X ⊓ Y) : ℝ) ∧
    (∑ v : Fin n → ZMod 2, uX4 X v * uX4 Y v) =
      (2 : ℝ) ^ (-(dist4 X Y / 2))

end Audit.A3914s5
