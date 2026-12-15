import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s2

noncomputable def sdim {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) X

noncomputable def sdist {n : ℕ} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  sdim X + sdim Y - 2 * sdim (X ⊓ Y)

def LinSpec {n : ℕ} (C : Set (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (h0 : (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) ∈ C) (op : C → C → C) : Prop :=
  (∀ X Y : C, op X Y = op Y X) ∧
  (∀ X Y Z : C, op (op X Y) Z = op X (op Y Z)) ∧
  (∀ X : C, op X ⟨⊥, h0⟩ = X) ∧
  (∀ X : C, op X X = ⟨⊥, h0⟩) ∧
  (∀ X Y Z : C, sdist X.val Y.val = sdist (op X Z).val (op Y Z).val)

def IsLinCode {n : ℕ} (C : Set (Submodule (ZMod 2) (Fin n → ZMod 2))) : Prop :=
  ∃ h0 : (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) ∈ C,
    ∃ op : C → C → C, LinSpec C h0 op

def smulF {n : ℕ} (C : Set (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (h0 : (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) ∈ C) (a : ZMod 2) (X : C) : C :=
  if a = 0 then ⟨⊥, h0⟩ else X

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ C : Set (Submodule (ZMod 2) (Fin n → ZMod 2)),
      IsLinCode C →
      ∃ h0 : (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) ∈ C,
        ∃ op : C → C → C,
          LinSpec C h0 op ∧
          (∀ X : C, smulF C h0 0 X = ⟨⊥, h0⟩) ∧
          (∀ X : C, smulF C h0 1 X = X) ∧
          (∀ (a b : ZMod 2) (X : C),
            smulF C h0 (a + b) X = op (smulF C h0 a X) (smulF C h0 b X)) ∧
          (∀ (a b : ZMod 2) (X : C),
            smulF C h0 (a * b) X = smulF C h0 a (smulF C h0 b X)) ∧
          (∀ (a : ZMod 2) (X Y : C),
            smulF C h0 a (op X Y) = op (smulF C h0 a X) (smulF C h0 a Y)) ∧
          (∀ a : ZMod 2, smulF C h0 a ⟨⊥, h0⟩ = ⟨⊥, h0⟩) ∧
          (∃ k : ℕ, Nat.card C = 2 ^ k)

end Audit.A3914s2
