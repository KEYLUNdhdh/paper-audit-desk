import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s31

noncomputable def sdim7 {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) ↥X
noncomputable def sdist7 {n : ℕ} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℤ :=
  (sdim7 X : ℤ) + (sdim7 Y : ℤ) - 2 * (sdim7 (X ⊓ Y) : ℤ)
def IsLinearCode7 {n : ℕ} (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))) (op : Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  C.Nonempty ∧ ⊥ ∈ C ∧ (∀ X ∈ C, ∀ Y ∈ C, op X Y ∈ C) ∧ (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, op (op X Y) Z = op X (op Y Z)) ∧ (∀ X ∈ C, ∀ Y ∈ C, op X Y = op Y X) ∧ (∀ X ∈ C, op X ⊥ = X) ∧ (∀ X ∈ C, op X X = ⊥) ∧ (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, sdist7 X Y = sdist7 (op X Z) (op Y Z))
noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))) (op : Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2)), IsLinearCode7 C op → ⊤ ∈ C → ∀ X ∈ C, op X ⊤ ∈ C ∧ op (op X ⊤) ⊤ = X ∧ sdim7 (op X ⊤) = n - sdim7 X ∧ ∀ k : ℕ, sdim7 X = k → sdim7 (op X ⊤) = n - k

end Audit.A3914s31
