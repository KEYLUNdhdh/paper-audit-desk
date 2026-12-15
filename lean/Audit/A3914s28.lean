import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s28

noncomputable def dimSub {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) X

noncomputable def distSub {n : ℕ} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  dimSub X + dimSub Y - 2 * dimSub (X ⊓ Y)

noncomputable def gramMat {n : ℕ} (Cf : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))) : Matrix Cf Cf ℝ :=
  fun X Y => (2 : ℝ) ^ (-((distSub X.1 Y.1 : ℝ) / 2))

noncomputable def eigVal {n : ℕ} {Cf : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))} (chi : Cf → ℂ) : ℝ :=
  ∑ Z : Cf, (2 : ℝ) ^ (-((dimSub Z.1 : ℝ) / 2)) * (chi Z).re

noncomputable def indVec {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : (Fin n → ZMod 2) → ℝ :=
  Set.indicator (↑X) (fun _ => 1)

def IsCharLin {n : ℕ} {Cf : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))}
    (addOp : Cf → Cf → Cf) (chi : Cf → ℂ) : Prop :=
  (∀ X Y : Cf, chi (addOp X Y) = chi X * chi Y) ∧ ∀ X : Cf, chi X ≠ 0

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (Cf : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))),
  ∀ (addOp : Cf → Cf → Cf),
  ∀ (h0 : (0 : Submodule (ZMod 2) (Fin n → ZMod 2)) ∈ Cf),
  (∀ X Y Z : Cf, addOp (addOp X Y) Z = addOp X (addOp Y Z)) →
  (∀ X Y : Cf, addOp X Y = addOp Y X) →
  (∀ X : Cf, addOp X ⟨0, h0⟩ = X ∧ addOp ⟨0, h0⟩ X = X) →
  (∀ X : Cf, addOp X X = ⟨0, h0⟩) →
  (∀ X Y Z : Cf, distSub (addOp X Z).1 (addOp Y Z).1 = distSub X.1 Y.1) →
  (∀ X Y : Cf, dimSub (addOp X Y).1 = distSub X.1 Y.1) →
  ((∀ chi : Cf → ℂ, IsCharLin addOp chi →
      (gramMat Cf).mulVec (fun X : Cf => (chi X).re) =
        eigVal chi • (fun X : Cf => (chi X).re)) ∧
    ((LinearIndependent ℝ
        (fun chi : {chi : Cf → ℂ // IsCharLin addOp chi} => fun X : Cf => (chi.1 X).re) ∧
      Submodule.span ℝ (Set.range
        (fun chi : {chi : Cf → ℂ // IsCharLin addOp chi} => fun X : Cf => (chi.1 X).re)) = ⊤) ∧
      ((gramMat Cf).det ≠ 0 ↔
        ∀ chi : Cf → ℂ, IsCharLin addOp chi → eigVal chi ≠ 0))) ∧
    ((gramMat Cf).det = 0 →
      ∃ chi : Cf → ℂ, IsCharLin addOp chi ∧ (∃ X : Cf, chi X ≠ 1) ∧
        ∑ X : Cf, ((chi X).re * (2 : ℝ) ^ (-((dimSub X.1 : ℝ) / 2))) • indVec X.1 = 0)

end Audit.A3914s28
