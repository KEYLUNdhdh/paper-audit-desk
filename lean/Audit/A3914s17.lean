import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s17

noncomputable def subspaceDist {n : ℕ} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℤ :=
  (Module.finrank (ZMod 2) X : ℤ) + (Module.finrank (ZMod 2) Y : ℤ)
    - 2 * (Module.finrank (ZMod 2) (X ⊓ Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℤ)

noncomputable def indicatorVec {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) → ℝ :=
  fun v => Set.indicator (X : Set (Fin n → ZMod 2)) (fun _ => (1 : ℝ)) v

noncomputable def normalizedIndicatorVec {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) → ℝ :=
  fun v => (2 : ℝ) ^ (-((Module.finrank (ZMod 2) X : ℝ) / 2)) * indicatorVec X v

def IsBasisVec {n : ℕ} {ι : Type} (f : ι → ((Fin n → ZMod 2) → ℝ)) : Prop :=
  LinearIndependent ℝ f ∧ Submodule.span ℝ (Set.range f) = ⊤

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (C : Set (Submodule (ZMod 2) (Fin n → ZMod 2))),
      ∀ (h0 : (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) ∈ C),
        ∀ (op : C → C → C),
          (∀ X Y : C, op X Y = op Y X) →
          (∀ X Y Z : C, op (op X Y) Z = op X (op Y Z)) →
          (∀ X : C, op X ⟨⊥, h0⟩ = X) →
          (∀ X : C, op X X = ⟨⊥, h0⟩) →
          (∀ X Y Z : C,
            subspaceDist X.1 Y.1 = subspaceDist (op X Z).1 (op Y Z).1) →
            (Nat.card C = 2 ^ n ↔
              IsBasisVec (fun X : C => normalizedIndicatorVec X.1)) ∧
            (IsBasisVec (fun X : C => normalizedIndicatorVec X.1) ↔
              IsBasisVec (fun X : C => indicatorVec X.1))

end Audit.A3914s17
