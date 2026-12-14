import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s1

structure RMC where
  Obj : Type
  Hom : Obj -> Obj -> Type
  comp : ∀ {X Y Z : Obj}, Hom Y Z -> Hom X Y -> Hom X Z
  idm : ∀ X : Obj, Hom X X
  smp : Obj -> Obj -> Obj
  smpHom : ∀ {A B C' D : Obj}, Hom A B -> Hom C' D -> Hom (smp A C') (smp B D)
  unitObj : Obj
  gamma : ∀ L M N : Obj, Hom (smp L (smp M N)) (smp (smp L M) N)
  eta : ∀ M : Obj, Hom M (smp unitObj M)
  eps : ∀ M : Obj, Hom (smp M unitObj) M
  smp_id : ∀ A B : Obj, smpHom (idm A) (idm B) = idm (smp A B)
  smp_comp : ∀ {A B C' D E F : Obj} (f : Hom A B) (g : Hom B C') (h : Hom D E) (i : Hom E F), smpHom (comp g f) (comp i h) = comp (smpHom g i) (smpHom f h)
  smc1 : ∀ K L M N : Obj, comp (comp (smpHom (gamma K L M) (idm N)) (gamma K (smp L M) N)) (smpHom (idm K) (gamma L M N)) = comp (gamma (smp K L) M N) (gamma K L (smp M N))
  smc2 : ∀ M N : Obj, comp (gamma unitObj M N) (eta (smp M N)) = smpHom (eta M) (idm N)
  smc3 : ∀ M N : Obj, comp (eps (smp M N)) (gamma M N unitObj) = smpHom (idm M) (eps N)
  smc4 : ∀ M N : Obj, comp (comp (smpHom (eps M) (idm N)) (gamma M unitObj N)) (smpHom (idm M) (eta N)) = idm (smp M N)
  smc5 : comp (eps unitObj) (eta unitObj) = idm unitObj
def muOf (C : RMC) (M : C.Obj) : C.Hom (C.smp C.unitObj (C.smp C.unitObj M)) (C.smp C.unitObj M) :=
  C.comp (C.smpHom (C.eps C.unitObj) (C.idm M)) (C.gamma C.unitObj C.unitObj M)
def deltaOf (C : RMC) (M : C.Obj) : C.Hom (C.smp M C.unitObj) (C.smp (C.smp M C.unitObj) C.unitObj) :=
  C.comp (C.gamma M C.unitObj C.unitObj) (C.smpHom (C.idm M) (C.eta C.unitObj))
def claim_1 : Prop :=
  ∀ C : RMC, ∀ M : C.Obj,
  (C.comp (muOf C M) (C.smpHom (C.idm C.unitObj) (muOf C M)) = C.comp (muOf C M) (muOf C (C.smp C.unitObj M))) ∧
  (C.comp (muOf C M) (C.eta (C.smp C.unitObj M)) = C.idm (C.smp C.unitObj M)) ∧
  (C.comp (muOf C M) (C.smpHom (C.idm C.unitObj) (C.eta M)) = C.idm (C.smp C.unitObj M)) ∧
  (∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp (muOf C Y) (C.smpHom (C.idm C.unitObj) (C.smpHom (C.idm C.unitObj) f)) = C.comp (C.smpHom (C.idm C.unitObj) f) (muOf C X)) ∧
  (C.comp (C.smpHom (deltaOf C M) (C.idm C.unitObj)) (deltaOf C M) = C.comp (deltaOf C (C.smp M C.unitObj)) (deltaOf C M)) ∧
  (C.comp (C.eps (C.smp M C.unitObj)) (deltaOf C M) = C.idm (C.smp M C.unitObj)) ∧
  (C.comp (C.smpHom (C.eps M) (C.idm C.unitObj)) (deltaOf C M) = C.idm (C.smp M C.unitObj)) ∧
  (∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp (deltaOf C Y) (C.smpHom f (C.idm C.unitObj)) = C.comp (C.smpHom (C.smpHom f (C.idm C.unitObj)) (C.idm C.unitObj)) (deltaOf C X)) ∧
  (C.comp (C.comp (C.smpHom (muOf C M) (C.idm C.unitObj)) (C.gamma C.unitObj (C.smp C.unitObj M) C.unitObj)) (C.smpHom (C.idm C.unitObj) (C.gamma C.unitObj M C.unitObj)) = C.comp (C.gamma C.unitObj M C.unitObj) (muOf C (C.smp M C.unitObj))) ∧
  (C.comp (C.comp (C.smpHom (C.gamma C.unitObj M C.unitObj) (C.idm C.unitObj)) (C.gamma C.unitObj (C.smp M C.unitObj) C.unitObj)) (C.smpHom (C.idm C.unitObj) (deltaOf C M)) = C.comp (deltaOf C (C.smp C.unitObj M)) (C.gamma C.unitObj M C.unitObj)) ∧
  (C.comp (C.gamma C.unitObj M C.unitObj) (C.eta (C.smp M C.unitObj)) = C.smpHom (C.eta M) (C.idm C.unitObj)) ∧
  (C.comp (C.eps (C.smp C.unitObj M)) (C.gamma C.unitObj M C.unitObj) = C.smpHom (C.idm C.unitObj) (C.eps M)) ∧
  (∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp (C.gamma C.unitObj Y C.unitObj) (C.smpHom (C.idm C.unitObj) (C.smpHom f (C.idm C.unitObj))) = C.comp (C.smpHom (C.smpHom (C.idm C.unitObj) f) (C.idm C.unitObj)) (C.gamma C.unitObj X C.unitObj))

end Audit.A3451s1
