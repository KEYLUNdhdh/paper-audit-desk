import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s9

structure RMData where
  Obj : Type
  Hom : Obj → Obj → Type
  idm : ∀ X : Obj, Hom X X
  compm : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  tObj : Obj → Obj → Obj
  tHom : ∀ {A B C D : Obj}, Hom A B → Hom C D → Hom (tObj A C) (tObj B D)
  compAssoc : ∀ {A B C D : Obj} (f : Hom C D) (g : Hom B C) (h : Hom A B), compm f (compm g h) = compm (compm f g) h
  idLeft : ∀ {A B : Obj} (f : Hom A B), compm (idm B) f = f
  idRight : ∀ {A B : Obj} (f : Hom A B), compm f (idm A) = f
  tId : ∀ (A B : Obj), tHom (idm A) (idm B) = idm (tObj A B)
  tComp : ∀ {A B C D E F : Obj} (f : Hom B C) (g : Hom A B) (h : Hom E F) (k : Hom D E), tHom (compm f g) (compm h k) = compm (tHom f h) (tHom g k)
  unit : Obj
  gamma : ∀ L M N : Obj, Hom (tObj L (tObj M N)) (tObj (tObj L M) N)
  eta : ∀ M : Obj, Hom M (tObj unit M)
  eps : ∀ M : Obj, Hom (tObj M unit) M
  smc1 : ∀ K L M N : Obj, compm (tHom (gamma K L M) (idm N)) (compm (gamma K (tObj L M) N) (tHom (idm K) (gamma L M N))) = compm (gamma (tObj K L) M N) (gamma K L (tObj M N))
  smc2 : ∀ M N : Obj, compm (gamma unit M N) (eta (tObj M N)) = tHom (eta M) (idm N)
  smc3 : ∀ M N : Obj, compm (eps (tObj M N)) (gamma M N unit) = tHom (idm M) (eps N)
  smc4 : ∀ M N : Obj, compm (tHom (eps M) (idm N)) (compm (gamma M unit N) (tHom (idm M) (eta N))) = idm (tObj M N)
  smc5 : compm (eps unit) (eta unit) = idm unit
structure QComod (S : RMData) where
  obj : S.Obj
  coact : S.Hom obj (S.tObj obj S.unit)
  coact1 : S.compm (S.tHom coact (S.idm S.unit)) coact = S.compm (S.compm (S.gamma obj S.unit S.unit) (S.tHom (S.idm obj) (S.eta S.unit))) coact
  coact2 : S.compm (S.eps obj) coact = S.idm obj
structure TMod (S : RMData) where
  obj : S.Obj
  act : S.Hom (S.tObj S.unit obj) obj
  act1 : S.compm act (S.tHom (S.idm S.unit) act) = S.compm act (S.compm (S.tHom (S.eps S.unit) (S.idm obj)) (S.gamma S.unit S.unit obj))
  act2 : S.compm act (S.eta obj) = S.idm obj
def lamQ (S : RMData) (L : QComod S) (r : S.Hom S.unit S.unit) : S.Hom L.obj L.obj :=
  S.compm (S.eps L.obj) (S.compm (S.tHom (S.idm L.obj) r) L.coact)
def lamT (S : RMData) (N : TMod S) (r : S.Hom S.unit S.unit) : S.Hom N.obj N.obj :=
  S.compm N.act (S.compm (S.tHom r (S.idm N.obj)) (S.eta N.obj))
def lam1QR (S : RMData) (L : QComod S) (r : S.Hom S.unit S.unit) : S.Hom (S.tObj L.obj S.unit) (S.tObj L.obj S.unit) :=
  S.tHom (lamQ S L r) (S.idm S.unit)
def lam2QR (S : RMData) (L : QComod S) (r : S.Hom S.unit S.unit) : S.Hom (S.tObj L.obj S.unit) (S.tObj L.obj S.unit) :=
  S.tHom (S.idm L.obj) r
def rho1QR (S : RMData) (L : QComod S) (r : S.Hom S.unit S.unit) : S.Hom (S.tObj L.obj S.unit) (S.tObj L.obj S.unit) :=
  S.compm (S.tHom (S.eps L.obj) (S.idm S.unit)) (S.compm (S.gamma L.obj S.unit S.unit) (S.compm (S.tHom (S.idm L.obj) (S.tHom r (S.idm S.unit))) (S.tHom (S.idm L.obj) (S.eta S.unit))))
def lam1RT (S : RMData) (M : TMod S) (r : S.Hom S.unit S.unit) : S.Hom (S.tObj S.unit M.obj) (S.tObj S.unit M.obj) :=
  S.tHom r (S.idm M.obj)
def lam2RT (S : RMData) (M : TMod S) (r : S.Hom S.unit S.unit) : S.Hom (S.tObj S.unit M.obj) (S.tObj S.unit M.obj) :=
  S.tHom (S.idm S.unit) (lamT S M r)
def rho1RT (S : RMData) (M : TMod S) (r : S.Hom S.unit S.unit) : S.Hom (S.tObj S.unit M.obj) (S.tObj S.unit M.obj) :=
  S.compm (S.tHom (S.eps S.unit) (S.idm M.obj)) (S.compm (S.gamma S.unit S.unit M.obj) (S.compm (S.tHom (S.idm S.unit) (S.tHom r (S.idm M.obj))) (S.tHom (S.idm S.unit) (S.eta M.obj))))
def HasEq (S : RMData) : Prop :=
  ∀ {X Y : S.Obj} (f g : S.Hom X Y), ∃ (Eo : S.Obj) (incl : S.Hom Eo X),
    S.compm f incl = S.compm g incl ∧
    ∀ (W : S.Obj) (h : S.Hom W X), S.compm f h = S.compm g h → ∃! u : S.Hom W Eo, S.compm incl u = h
def HasCoeq (S : RMData) : Prop :=
  ∀ {X Y : S.Obj} (f g : S.Hom X Y), ∃ (Qo : S.Obj) (proj : S.Hom Y Qo),
    S.compm proj f = S.compm proj g ∧
    ∀ (W : S.Obj) (h : S.Hom Y W), S.compm h f = S.compm h g → ∃! u : S.Hom Qo W, S.compm u proj = h
def claim_1 : Prop :=
  ∀ S : RMData, HasEq S →
    (∀ (L : QComod S) (Eo : S.Obj) (incl : S.Hom Eo (S.tObj L.obj S.unit)),
      (∀ r : S.Hom S.unit S.unit, S.compm (lam1QR S L r) incl = S.compm (rho1QR S L r) incl) →
      (∀ (W : S.Obj) (h : S.Hom W (S.tObj L.obj S.unit)),
        (∀ r : S.Hom S.unit S.unit, S.compm (lam1QR S L r) h = S.compm (rho1QR S L r) h) →
        ∃! u : S.Hom W Eo, S.compm incl u = h) →
      ∃! dz : S.Hom L.obj Eo,
        S.compm incl dz = L.coact ∧
        ∃ lamC : S.Hom S.unit S.unit → S.Hom Eo Eo,
          (∀ r : S.Hom S.unit S.unit, S.compm incl (lamC r) = S.compm (lam2QR S L r) incl) ∧
          (∀ r : S.Hom S.unit S.unit, S.compm dz (lamQ S L r) = S.compm (lamC r) dz)) ∧
    (HasCoeq S →
     ∀ (M : TMod S) (Qo : S.Obj) (proj : S.Hom (S.tObj S.unit M.obj) Qo),
      (∀ r : S.Hom S.unit S.unit, S.compm proj (rho1RT S M r) = S.compm proj (lam2RT S M r)) →
      (∀ (W : S.Obj) (h : S.Hom (S.tObj S.unit M.obj) W),
        (∀ r : S.Hom S.unit S.unit, S.compm h (rho1RT S M r) = S.compm h (lam2RT S M r)) →
        ∃! u : S.Hom Qo W, S.compm u proj = h) →
      ∃! aq : S.Hom Qo M.obj,
        S.compm aq proj = M.act ∧
        ∃ lamQb : S.Hom S.unit S.unit → S.Hom Qo Qo,
          (∀ r : S.Hom S.unit S.unit, S.compm (lamQb r) proj = S.compm proj (lam1RT S M r)) ∧
          (∀ r : S.Hom S.unit S.unit, S.compm aq (lamQb r) = S.compm (lamT S M r) aq))

end Audit.A3451s9
