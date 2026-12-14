import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s2

open CategoryTheory

def IsTorsionPair21 {C : Type 1} [CategoryTheory.Category.{0, 1} C] [Abelian.{0, 1} C]
    (X Y : C → Prop) : Prop :=
  (∀ (X0 Y0 : C) (hX : X X0) (hY : Y Y0) (f : X0 ⟶ Y0), f = 0) ∧
  ∀ A : C, ∃ (X0 Y0 : C) (hX : X X0) (hY : Y Y0) (i : X0 ⟶ A) (p : A ⟶ Y0) (h : i ≫ p = 0),
    ShortComplex.ShortExact (ShortComplex.mk i p h)

def IsTTFTriple21 (A : Type) [Ring A]
    (t : (ModuleCat.{0} A → Prop) × (ModuleCat.{0} A → Prop) × (ModuleCat.{0} A → Prop)) : Prop :=
  IsTorsionPair21 t.1 t.2.1 ∧ IsTorsionPair21 t.2.1 t.2.2

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A],
    Nonempty ({ t : (ModuleCat.{0} A → Prop) × (ModuleCat.{0} A → Prop) ×
        (ModuleCat.{0} A → Prop) // IsTTFTriple21 A t } ≃
      { I : Ideal A // I * I = I })

end Audit.A3543s2
