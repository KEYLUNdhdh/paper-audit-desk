import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s8

open CategoryTheory

universe u v

structure RightMonoidalCat (C : Type u) [Category.{v, u} C] where
  tensor : C × C ⥤ C
  unit : C
  gamma : ∀ L M N : C, tensor.obj (L, tensor.obj (M, N)) ⟶ tensor.obj (tensor.obj (L, M), N)
  eta : ∀ M : C, M ⟶ tensor.obj (unit, M)
  eps : ∀ M : C, tensor.obj (M, unit) ⟶ M
  gamma_nat : ∀ {L L' M M' N N' : C} (f : L ⟶ L') (g : M ⟶ M') (h : N ⟶ N'),
    tensor.map (f, tensor.map (g, h)) ≫ gamma L' M' N' =
      gamma L M N ≫ tensor.map (tensor.map (f, g), h)
  eta_nat : ∀ {M M' : C} (f : M ⟶ M'),
    eta M ≫ tensor.map (𝟙 unit, f) = f ≫ eta M'
  eps_nat : ∀ {M M' : C} (f : M ⟶ M'),
    tensor.map (f, 𝟙 unit) ≫ eps M' = eps M ≫ f
  smc1 : ∀ K L M N : C,
    tensor.map (𝟙 K, gamma L M N) ≫ gamma K (tensor.obj (L, M)) N ≫
        tensor.map (gamma K L M, 𝟙 N) =
      gamma K L (tensor.obj (M, N)) ≫ gamma (tensor.obj (K, L)) M N
  smc2 : ∀ M N : C,
    eta (tensor.obj (M, N)) ≫ gamma unit M N = tensor.map (eta M, 𝟙 N)
  smc3 : ∀ M N : C,
    gamma M N unit ≫ eps (tensor.obj (M, N)) = tensor.map (𝟙 M, eps N)
  smc4 : ∀ M N : C,
    tensor.map (𝟙 M, eta N) ≫ gamma M unit N ≫ tensor.map (eps M, 𝟙 N) =
      𝟙 (tensor.obj (M, N))
  smc5 : eta unit ≫ eps unit = 𝟙 unit

def smpObj {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C) (X Y : C) : C :=
  S.tensor.obj (X, Y)

def smpMap {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C) {X X' Y Y' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') : smpObj S X Y ⟶ smpObj S X' Y' :=
  S.tensor.map (f, g)

def muOf {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C) (M : C) :
    smpObj S S.unit (smpObj S S.unit M) ⟶ smpObj S S.unit M :=
  S.gamma S.unit S.unit M ≫ smpMap S (S.eps S.unit) (𝟙 M)

def deltaOf {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C) (M : C) :
    smpObj S M S.unit ⟶ smpObj S (smpObj S M S.unit) S.unit :=
  smpMap S (𝟙 M) (S.eta S.unit) ≫ S.gamma M S.unit S.unit

structure QComodule {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C) where
  obj : C
  coact : obj ⟶ smpObj S obj S.unit
  coact_comp : coact ≫ smpMap S coact (𝟙 S.unit) = coact ≫ deltaOf S obj
  coact_eps : coact ≫ S.eps obj = 𝟙 obj

structure TModule {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C) where
  obj : C
  act : smpObj S S.unit obj ⟶ obj
  act_comp : smpMap S (𝟙 S.unit) act ≫ act = muOf S obj ≫ act
  act_eta : S.eta obj ≫ act = 𝟙 obj

def IsLeftEObj {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C) (X : C)
    (lam : (S.unit ⟶ S.unit) → (X ⟶ X)) : Prop :=
  lam (𝟙 S.unit) = 𝟙 X ∧ ∀ r s : S.unit ⟶ S.unit, lam (r ≫ s) = lam r ≫ lam s

def lamOfComodule {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C)
    (L : QComodule.{u, v} S) (r : S.unit ⟶ S.unit) : L.obj ⟶ L.obj :=
  L.coact ≫ smpMap S (𝟙 L.obj) r ≫ S.eps L.obj

def lamOfModule {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C)
    (N : TModule.{u, v} S) (r : S.unit ⟶ S.unit) : N.obj ⟶ N.obj :=
  S.eta N.obj ≫ smpMap S r (𝟙 N.obj) ≫ N.act

def ComoduleHomPred {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C)
    (A B : QComodule.{u, v} S) (t : A.obj ⟶ B.obj) : Prop :=
  t ≫ B.coact = A.coact ≫ smpMap S t (𝟙 S.unit)

def ModuleHomPred {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C)
    (A B : TModule.{u, v} S) (t : A.obj ⟶ B.obj) : Prop :=
  smpMap S (𝟙 S.unit) t ≫ B.act = A.act ≫ t

def BareEObj {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C) : Type (max u v) :=
  Σ X : C, (S.unit ⟶ S.unit) → (X ⟶ X)

def claim_1 : Prop :=
  ∀ {C : Type u} [Category.{v, u} C] (S : RightMonoidalCat.{u, v} C)
    (L : QComodule.{u, v} S) (N : TModule.{u, v} S),
    IsLeftEObj S L.obj (lamOfComodule S L) ∧
    IsLeftEObj S N.obj (lamOfModule S N) ∧
    (∀ (A B : QComodule.{u, v} S) (t : A.obj ⟶ B.obj),
      ComoduleHomPred S A B t →
      ∀ r : S.unit ⟶ S.unit,
        lamOfComodule S A r ≫ t = t ≫ lamOfComodule S B r) ∧
    (∀ (A B : TModule.{u, v} S) (t : A.obj ⟶ B.obj),
      ModuleHomPred S A B t →
      ∀ r : S.unit ⟶ S.unit,
        lamOfModule S A r ≫ t = t ≫ lamOfModule S B r) ∧
    (∃ FzObj : QComodule.{u, v} S → BareEObj.{u, v} S,
      (∀ A : QComodule.{u, v} S, FzObj A = ⟨A.obj, lamOfComodule S A⟩) ∧
      ∃ FzMap : ∀ (A B : QComodule.{u, v} S),
          {t : A.obj ⟶ B.obj // ComoduleHomPred S A B t} → (A.obj ⟶ B.obj),
        (∀ (A B : QComodule.{u, v} S)
          (u1 u2 : {t : A.obj ⟶ B.obj // ComoduleHomPred S A B t}),
          FzMap A B u1 = FzMap A B u2 → u1 = u2) ∧
        (∀ (A B : QComodule.{u, v} S)
          (u1 : {t : A.obj ⟶ B.obj // ComoduleHomPred S A B t}), FzMap A B u1 = u1.1) ∧
        (∀ (A : QComodule.{u, v} S)
          (h : ComoduleHomPred S A A (𝟙 A.obj)),
          FzMap A A ⟨𝟙 A.obj, h⟩ = 𝟙 A.obj) ∧
        (∀ (A B D : QComodule.{u, v} S) (t : A.obj ⟶ B.obj) (uu : B.obj ⟶ D.obj)
          (ht : ComoduleHomPred S A B t) (hu : ComoduleHomPred S B D uu)
          (htu : ComoduleHomPred S A D (t ≫ uu)),
          FzMap A D ⟨t ≫ uu, htu⟩ = FzMap A B ⟨t, ht⟩ ≫ FzMap B D ⟨uu, hu⟩)) ∧
    (∃ FqObj : TModule.{u, v} S → BareEObj.{u, v} S,
      (∀ A : TModule.{u, v} S, FqObj A = ⟨A.obj, lamOfModule S A⟩) ∧
      ∃ FqMap : ∀ (A B : TModule.{u, v} S),
          {t : A.obj ⟶ B.obj // ModuleHomPred S A B t} → (A.obj ⟶ B.obj),
        (∀ (A B : TModule.{u, v} S)
          (u1 u2 : {t : A.obj ⟶ B.obj // ModuleHomPred S A B t}),
          FqMap A B u1 = FqMap A B u2 → u1 = u2) ∧
        (∀ (A B : TModule.{u, v} S)
          (u1 : {t : A.obj ⟶ B.obj // ModuleHomPred S A B t}), FqMap A B u1 = u1.1) ∧
        (∀ (A : TModule.{u, v} S)
          (h : ModuleHomPred S A A (𝟙 A.obj)),
          FqMap A A ⟨𝟙 A.obj, h⟩ = 𝟙 A.obj) ∧
        (∀ (A B D : TModule.{u, v} S) (t : A.obj ⟶ B.obj) (uu : B.obj ⟶ D.obj)
          (ht : ModuleHomPred S A B t) (hu : ModuleHomPred S B D uu)
          (htu : ModuleHomPred S A D (t ≫ uu)),
          FqMap A D ⟨t ≫ uu, htu⟩ = FqMap A B ⟨t, ht⟩ ≫ FqMap B D ⟨uu, hu⟩))

end Audit.A3451s8
