import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3056s3

structure ModData where
  Obj : Type
  sub : Obj → Obj → Prop
  quot : Obj → Obj → Prop
  extension : Obj → Obj → Obj → Prop
  kerRel : Obj → Obj → Obj → Prop
  sumRel : Obj → Obj → Obj → Prop

inductive GenCls (D : ModData) (W : Set D.Obj) : D.Obj → Prop where
  | base {X : D.Obj} : X ∈ W → GenCls D W X
  | quotStep {X Y : D.Obj} : GenCls D W X → D.quot X Y → GenCls D W Y
  | sumStep {X Y Z : D.Obj} : GenCls D W X → GenCls D W Y → D.sumRel X Y Z → GenCls D W Z

inductive FiltCls (D : ModData) (W : Set D.Obj) : D.Obj → Prop where
  | genStep {X : D.Obj} : GenCls D W X → FiltCls D W X
  | extendStep {A B X : D.Obj} : FiltCls D W A → FiltCls D W B → D.extension A B X → FiltCls D W X

def TOf (D : ModData) (W : Set D.Obj) : Set D.Obj :=
  {X | FiltCls D W X}

def AlphaSet (D : ModData) (T : Set D.Obj) : Set D.Obj :=
  {X | X ∈ T ∧ ∀ (Y Kk : D.Obj), Y ∈ T → D.kerRel Y X Kk → Kk ∈ T}

def IsWide (D : ModData) (W : Set D.Obj) : Prop :=
  (∀ (X Y : D.Obj), X ∈ W → D.sub Y X → Y ∈ W) ∧
  (∀ (X Y : D.Obj), X ∈ W → D.quot X Y → Y ∈ W) ∧
  (∀ (A B X : D.Obj), A ∈ W → B ∈ W → D.extension A B X → X ∈ W) ∧
  (∀ (Y X Kk : D.Obj), Y ∈ W → X ∈ W → D.kerRel Y X Kk → Kk ∈ W)

def IsTorsion (D : ModData) (T : Set D.Obj) : Prop :=
  (∀ (X Y : D.Obj), X ∈ T → D.quot X Y → Y ∈ T) ∧
  (∀ (A B X : D.Obj), A ∈ T → B ∈ T → D.extension A B X → X ∈ T)

def claim_1 : Prop :=
  ∀ (Kk A : Type) [Field Kk] [Ring A] [Algebra Kk A] [FiniteDimensional Kk A] [IsAlgClosed Kk]
    (D : ModData) (W : Set D.Obj),
    IsWide D W →
    W = AlphaSet D (TOf D W) ∧
    IsTorsion D (TOf D W) ∧
    ∀ (W1 W2 : Set D.Obj), IsWide D W1 → IsWide D W2 → TOf D W1 = TOf D W2 → W1 = W2

end Audit.A3056s3
