import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s4

noncomputable def dimX3 {n : Nat} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : Nat :=
  Module.finrank (ZMod 2) ↥X
noncomputable def indX3 {n : Nat} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) → ℝ :=
  Set.indicator (X : Set (Fin n → ZMod 2)) (fun _ => 1)
noncomputable def claim_1 : Prop :=
  ∀ (n : Nat) (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)),
    (∑ v : Fin n → ZMod 2, indX3 X v * indX3 Y v) =
      (Nat.card ↥(X ⊓ Y) : ℝ) ∧
    (Nat.card ↥(X ⊓ Y) : ℝ) = (2 : ℝ) ^ (dimX3 (X ⊓ Y))

end Audit.A3914s4
