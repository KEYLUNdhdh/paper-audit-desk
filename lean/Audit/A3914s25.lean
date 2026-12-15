import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s25

noncomputable def sdim1 {K : Type} [Field K] {n : ℕ} (X : Submodule K (Fin n → K)) : ℕ :=
  Module.finrank K ↥X
noncomputable def sdist1 {K : Type} [Field K] {n : ℕ} (X Y : Submodule K (Fin n → K)) : ℤ :=
  (sdim1 X : ℤ) + (sdim1 Y : ℤ) - 2 * (sdim1 (X ⊓ Y) : ℤ)
def IsLinearCode1 {K : Type} [Field K] {n : ℕ} (C : Finset (Submodule K (Fin n → K))) (op : Submodule K (Fin n → K) → Submodule K (Fin n → K) → Submodule K (Fin n → K)) : Prop :=
  C.Nonempty ∧ ⊥ ∈ C ∧ (∀ X ∈ C, ∀ Y ∈ C, op X Y ∈ C) ∧ (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, op (op X Y) Z = op X (op Y Z)) ∧ (∀ X ∈ C, ∀ Y ∈ C, op X Y = op Y X) ∧ (∀ X ∈ C, op X ⊥ = X) ∧ (∀ X ∈ C, op X X = ⊥) ∧ (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, sdist1 X Y = sdist1 (op X Z) (op Y Z))
def Equidistant1 {K : Type} [Field K] {n : ℕ} (C : Finset (Submodule K (Fin n → K))) : Prop :=
  ∃ d : ℤ, ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → sdist1 X Y = d
noncomputable def claim_1 : Prop :=
  ∀ (n q : ℕ), IsPrimePow q → 2 < q → ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K = q → ∃ (C : Finset (Submodule K (Fin n → K))) (op : Submodule K (Fin n → K) → Submodule K (Fin n → K) → Submodule K (Fin n → K)), IsLinearCode1 C op ∧ Equidistant1 C ∧ 2 ^ n < C.card

end Audit.A3914s25
