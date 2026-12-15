import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s2

structure RCat where
  Obj : Type
  Hom : Obj → Obj → Type
  idm : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  tObj : Obj → Obj → Obj
  tHom : ∀ {X Y U V}, Hom X Y → Hom U V → Hom (tObj X U) (tObj Y V)
  tHom_id : ∀ (X U : Obj), tHom (idm X) (idm U) = idm (tObj X U)
  tHom_comp : ∀ {X Y Z U V W} (f : Hom Y Z) (g : Hom X Y) (h : Hom V W) (k : Hom U V), tHom (comp f g) (comp h k) = comp (tHom f h) (tHom g k)
  unit : Obj
  gamma : ∀ L M N, Hom (tObj L (tObj M N)) (tObj (tObj L M) N)
  eta : ∀ M, Hom M (tObj unit M)
  eps : ∀ M, Hom (tObj M unit) M
  gamma_nat : ∀ {L L' M M' N N'} (f : Hom L L') (g : Hom M M') (h : Hom N N'), comp (gamma L' M' N') (tHom f (tHom g h)) = comp (tHom (tHom f g) h) (gamma L M N)
  eta_nat : ∀ {M M'} (f : Hom M M'), comp (eta M') f = comp (tHom (idm unit) f) (eta M)
  eps_nat : ∀ {M M'} (f : Hom M M'), comp (eps M') (tHom f (idm unit)) = comp f (eps M)
  smc1 : ∀ K L M N, comp (tHom (gamma K L M) (idm N)) (comp (gamma K (tObj L M) N) (tHom (idm K) (gamma L M N))) = comp (gamma (tObj K L) M N) (gamma K L (tObj M N))
  smc2 : ∀ M N, comp (gamma unit M N) (eta (tObj M N)) = tHom (eta M) (idm N)
  smc3 : ∀ M N, comp (eps (tObj M N)) (gamma M N unit) = tHom (idm M) (eps N)
  smc4 : ∀ M N, comp (tHom (eps M) (idm N)) (comp (gamma M unit N) (tHom (idm M) (eta N))) = idm (tObj M N)
  smc5 : comp (eps unit) (eta unit) = idm unit

def muOf (C : RCat) (M : C.Obj) : C.Hom (C.tObj C.unit (C.tObj C.unit M)) (C.tObj C.unit M) :=
  C.comp (C.tHom (C.eps C.unit) (C.idm M)) (C.gamma C.unit C.unit M)

def deltaOf (C : RCat) (M : C.Obj) : C.Hom (C.tObj M C.unit) (C.tObj (C.tObj M C.unit) C.unit) :=
  C.comp (C.gamma M C.unit C.unit) (C.tHom (C.idm M) (C.eta C.unit))

structure RightMonFun (A B : RCat) where
  obj : A.Obj → B.Obj
  hom : ∀ {X Y}, A.Hom X Y → B.Hom (obj X) (obj Y)
  hom_id : ∀ X, hom (A.idm X) = B.idm (obj X)
  hom_comp : ∀ {X Y Z} (f : A.Hom Y Z) (g : A.Hom X Y), hom (A.comp f g) = B.comp (hom f) (hom g)
  zero : B.Hom B.unit (obj A.unit)
  two : ∀ X Y, B.Hom (B.tObj (obj X) (obj Y)) (obj (A.tObj X Y))
  two_nat : ∀ {X X' Y Y'} (f : A.Hom X X') (g : A.Hom Y Y'), B.comp (hom (A.tHom f g)) (two X Y) = B.comp (two X' Y') (B.tHom (hom f) (hom g))
  smf1 : ∀ X Y Z, B.comp (hom (A.gamma X Y Z)) (B.comp (two X (A.tObj Y Z)) (B.tHom (B.idm (obj X)) (two Y Z))) = B.comp (two (A.tObj X Y) Z) (B.comp (B.tHom (two X Y) (B.idm (obj Z))) (B.gamma (obj X) (obj Y) (obj Z)))
  smf2 : ∀ X, B.comp (two A.unit X) (B.comp (B.tHom zero (B.idm (obj X))) (B.eta (obj X))) = hom (A.eta X)
  smf3 : ∀ X, B.comp (hom (A.eps X)) (B.comp (two X A.unit) (B.tHom (B.idm (obj X)) zero)) = B.eps (obj X)

structure OpMonFun (A B : RCat) where
  obj : A.Obj → B.Obj
  hom : ∀ {X Y}, A.Hom X Y → B.Hom (obj X) (obj Y)
  hom_id : ∀ X, hom (A.idm X) = B.idm (obj X)
  hom_comp : ∀ {X Y Z} (f : A.Hom Y Z) (g : A.Hom X Y), hom (A.comp f g) = B.comp (hom f) (hom g)
  zero : B.Hom (obj A.unit) B.unit
  two : ∀ X Y, B.Hom (obj (A.tObj X Y)) (B.tObj (obj X) (obj Y))
  two_nat : ∀ {X X' Y Y'} (f : A.Hom X X') (g : A.Hom Y Y'), B.comp (B.tHom (hom f) (hom g)) (two X Y) = B.comp (two X' Y') (hom (A.tHom f g))
  op1 : ∀ X Y Z, B.comp (B.gamma (obj X) (obj Y) (obj Z)) (B.comp (B.tHom (B.idm (obj X)) (two Y Z)) (two X (A.tObj Y Z))) = B.comp (B.tHom (two X Y) (B.idm (obj Z))) (B.comp (two (A.tObj X Y) Z) (hom (A.gamma X Y Z)))
  op2 : ∀ X, B.comp (B.tHom zero (B.idm (obj X))) (B.comp (two A.unit X) (hom (A.eta X))) = B.eta (obj X)
  op3 : ∀ X, B.comp (B.eps (obj X)) (B.comp (B.tHom (B.idm (obj X)) zero) (two X A.unit)) = hom (A.eps X)

def phiOf {A B : RCat} (F : RightMonFun A B) (M : A.Obj) : B.Hom (B.tObj B.unit (F.obj M)) (F.obj (A.tObj A.unit M)) :=
  B.comp (F.two A.unit M) (B.tHom F.zero (B.idm (F.obj M)))

def psiOf {A B : RCat} (G : OpMonFun A B) (M : A.Obj) : B.Hom (G.obj (A.tObj M A.unit)) (B.tObj (G.obj M) B.unit) :=
  B.comp (B.tHom (B.idm (G.obj M)) G.zero) (G.two M A.unit)

def MonadMorphWith {A B : RCat} (F : RightMonFun A B) : Prop :=
  (∀ M, B.comp (F.hom (muOf A M)) (B.comp (phiOf F (A.tObj A.unit M)) (B.tHom (B.idm B.unit) (phiOf F M))) = B.comp (phiOf F M) (muOf B (F.obj M))) ∧
  (∀ M, F.hom (A.eta M) = B.comp (phiOf F M) (B.eta (F.obj M)))

def ComonadMorphWith {A B : RCat} (G : OpMonFun A B) : Prop :=
  (∀ M, B.comp (deltaOf B (G.obj M)) (psiOf G M) = B.comp (B.tHom (psiOf G M) (B.idm B.unit)) (B.comp (psiOf G (A.tObj M A.unit)) (G.hom (deltaOf A M)))) ∧
  (∀ M, B.comp (B.eps (G.obj M)) (psiOf G M) = G.hom (A.eps M))

def claim_1 : Prop :=
  ∀ (A B : RCat) (F : RightMonFun A B), MonadMorphWith F ∧ ∀ (G : OpMonFun A B), ComonadMorphWith G

end Audit.A3451s2
