import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s8

structure RMC where
  Obj : Type
  Hom : Obj → Obj → Type
  idd : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  tens : Obj → Obj → Obj
  tensHom : ∀ {X Y X' Y' : Obj}, Hom X X' → Hom Y Y' → Hom (tens X Y) (tens X' Y')
  unit : Obj
  gamma : ∀ L M N : Obj, Hom (tens L (tens M N)) (tens (tens L M) N)
  eta : ∀ M : Obj, Hom M (tens unit M)
  eps : ∀ M : Obj, Hom (tens M unit) M
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp (idd Y) f = f ∧ comp f (idd X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom Y Z) (g : Hom X Y) (h : Hom W X), comp (comp f g) h = comp f (comp g h)
  tens_id : ∀ X Y : Obj, tensHom (idd X) (idd Y) = idd (tens X Y)
  tens_comp : ∀ {X Y X' Y' X'' Y'' : Obj} (f : Hom X' X'') (g : Hom X X') (f' : Hom Y' Y'') (g' : Hom Y Y'), tensHom (comp f g) (comp f' g') = comp (tensHom f f') (tensHom g g')
  gamma_nat : ∀ {L M N L' M' N' : Obj} (a : Hom L L') (b : Hom M M') (c : Hom N N'), comp (tensHom (tensHom a b) c) (gamma L M N) = comp (gamma L' M' N') (tensHom a (tensHom b c))
  eta_nat : ∀ {M N : Obj} (f : Hom M N), comp (tensHom (idd unit) f) (eta M) = comp (eta N) f
  eps_nat : ∀ {M N : Obj} (f : Hom M N), comp f (eps M) = comp (eps N) (tensHom f (idd unit))
  smc1 : ∀ K L M N : Obj, comp (comp (tensHom (gamma K L M) (idd N)) (gamma K (tens L M) N)) (tensHom (idd K) (gamma L M N)) = comp (gamma (tens K L) M N) (gamma K L (tens M N))
  smc2 : ∀ M N : Obj, comp (gamma unit M N) (eta (tens M N)) = tensHom (eta M) (idd N)
  smc3 : ∀ M N : Obj, comp (eps (tens M N)) (gamma M N unit) = tensHom (idd M) (eps N)
  smc4 : ∀ M N : Obj, comp (comp (tensHom (eps M) (idd N)) (gamma M unit N)) (tensHom (idd M) (eta N)) = idd (tens M N)
  smc5 : comp (eps unit) (eta unit) = idd unit

def deltaOf (C : RMC) (M : C.Obj) : C.Hom (C.tens M C.unit) (C.tens (C.tens M C.unit) C.unit) :=
  C.comp (C.gamma M C.unit C.unit) (C.tensHom (C.idd M) (C.eta C.unit))

def muOf (C : RMC) (M : C.Obj) : C.Hom (C.tens C.unit (C.tens C.unit M)) (C.tens C.unit M) :=
  C.comp (C.tensHom (C.eps C.unit) (C.idd M)) (C.gamma C.unit C.unit M)

structure QComod (C : RMC) where
  obj : C.Obj
  coact : C.Hom obj (C.tens obj C.unit)
  coact1 : C.comp (C.tensHom coact (C.idd C.unit)) coact = C.comp (deltaOf C obj) coact
  coact2 : C.comp (C.eps obj) coact = C.idd obj

structure TMod (C : RMC) where
  obj : C.Obj
  act : C.Hom (C.tens C.unit obj) obj
  act1 : C.comp act (C.tensHom (C.idd C.unit) act) = C.comp act (muOf C obj)
  act2 : C.comp act (C.eta obj) = C.idd obj

structure EObj (C : RMC) where
  obj : C.Obj
  lam : C.Hom C.unit C.unit → C.Hom obj obj

def HomQ (C : RMC) (L N : QComod C) : Type :=
  { t : C.Hom L.obj N.obj // C.comp N.coact t = C.comp (C.tensHom t (C.idd C.unit)) L.coact }

def HomT (C : RMC) (M N : TMod C) : Type :=
  { t : C.Hom M.obj N.obj // C.comp t M.act = C.comp N.act (C.tensHom (C.idd C.unit) t) }

def HomE (C : RMC) (L N : EObj C) : Type :=
  C.Hom L.obj N.obj

def lamComod (C : RMC) (L : QComod C) (r : C.Hom C.unit C.unit) : C.Hom L.obj L.obj :=
  C.comp (C.eps L.obj) (C.comp (C.tensHom (C.idd L.obj) r) L.coact)

def lamMod (C : RMC) (N : TMod C) (r : C.Hom C.unit C.unit) : C.Hom N.obj N.obj :=
  C.comp N.act (C.comp (C.tensHom r (C.idd N.obj)) (C.eta N.obj))

def FzObj (C : RMC) (L : QComod C) : EObj C where
  obj := L.obj
  lam := lamComod C L

def FqObj (C : RMC) (N : TMod C) : EObj C where
  obj := N.obj
  lam := lamMod C N

def FzHom (C : RMC) {L N : QComod C} (t : HomQ C L N) : HomE C (FzObj C L) (FzObj C N) :=
  t.val

def FqHom (C : RMC) {M N : TMod C} (t : HomT C M N) : HomE C (FqObj C M) (FqObj C N) :=
  t.val

def claim_1 : Prop :=
  ∀ (C : RMC) (L : QComod C) (N : TMod C),
    (lamComod C L (C.idd C.unit) = C.idd L.obj ∧ ∀ r s : C.Hom C.unit C.unit, lamComod C L (C.comp r s) = C.comp (lamComod C L r) (lamComod C L s)) ∧
    (lamMod C N (C.idd C.unit) = C.idd N.obj ∧ ∀ r s : C.Hom C.unit C.unit, lamMod C N (C.comp r s) = C.comp (lamMod C N r) (lamMod C N s)) ∧
    (∀ {L' N' : QComod C} (t : HomQ C L' N') (r : C.Hom C.unit C.unit), C.comp t.val (lamComod C L' r) = C.comp (lamComod C N' r) t.val) ∧
    (∀ {M' N' : TMod C} (t : HomT C M' N') (r : C.Hom C.unit C.unit), C.comp t.val (lamMod C M' r) = C.comp (lamMod C N' r) t.val) ∧
    ((FzObj C L).obj = L.obj ∧ (FzObj C L).lam = lamComod C L ∧ (FqObj C N).obj = N.obj ∧ (FqObj C N).lam = lamMod C N) ∧
    (∀ {L' N' : QComod C} (t : HomQ C L' N'), FzHom C t = t.val) ∧
    (∀ {M' N' : TMod C} (t : HomT C M' N'), FqHom C t = t.val) ∧
    (∀ {L' N' : QComod C} (a b : HomQ C L' N'), FzHom C a = FzHom C b → a = b) ∧
    (∀ {M' N' : TMod C} (a b : HomT C M' N'), FqHom C a = FqHom C b → a = b)

end Audit.A3451s8
