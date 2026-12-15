import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s19

structure SkCat where
  Obj : Type
  Hom : Obj → Obj → Type
  comp : ∀ {A B C : Obj}, Hom B C → Hom A B → Hom A C
  idMor : ∀ A : Obj, Hom A A
  comp_assoc : ∀ {A B C D : Obj} (f : Hom C D) (g : Hom B C) (h : Hom A B), comp f (comp g h) = comp (comp f g) h
  comp_id_left : ∀ {A B : Obj} (f : Hom A B), comp (idMor B) f = f
  comp_id_right : ∀ {A B : Obj} (f : Hom A B), comp f (idMor A) = f
structure RMStr (K : SkCat) (R : K.Obj) where
  tObj : K.Obj → K.Obj → K.Obj
  tMor : ∀ {A B C D : K.Obj}, K.Hom A B → K.Hom C D → K.Hom (tObj A C) (tObj B D)
  gamma : ∀ L M N : K.Obj, K.Hom (tObj L (tObj M N)) (tObj (tObj L M) N)
  eta : ∀ M : K.Obj, K.Hom M (tObj R M)
  eps : ∀ M : K.Obj, K.Hom (tObj M R) M
  tMor_id : ∀ {A C : K.Obj}, tMor (K.idMor A) (K.idMor C) = K.idMor (tObj A C)
  tMor_comp : ∀ {A B C D E F : K.Obj} (f : K.Hom B C) (g : K.Hom A B) (h : K.Hom E F) (i : K.Hom D E), K.comp (tMor f h) (tMor g i) = tMor (K.comp f g) (K.comp h i)
  gammaNat : ∀ {L L' M M' N N' : K.Obj} (f : K.Hom L L') (g : K.Hom M M') (h : K.Hom N N'), K.comp (gamma L' M' N') (tMor f (tMor g h)) = K.comp (tMor (tMor f g) h) (gamma L M N)
  etaNat : ∀ {M M' : K.Obj} (f : K.Hom M M'), K.comp (eta M') f = K.comp (tMor (K.idMor R) f) (eta M)
  epsNat : ∀ {M M' : K.Obj} (f : K.Hom M M'), K.comp (eps M') (tMor f (K.idMor R)) = K.comp f (eps M)
  s1 : ∀ A B C D : K.Obj, K.comp (tMor (gamma A B C) (K.idMor D)) (K.comp (gamma A (tObj B C) D) (tMor (K.idMor A) (gamma B C D))) = K.comp (gamma (tObj A B) C D) (gamma A B (tObj C D))
  s2 : ∀ M N : K.Obj, K.comp (gamma R M N) (eta (tObj M N)) = tMor (eta M) (K.idMor N)
  s3 : ∀ M N : K.Obj, K.comp (eps (tObj M N)) (gamma M N R) = tMor (K.idMor M) (eps N)
  s4 : ∀ M N : K.Obj, K.comp (tMor (eps M) (K.idMor N)) (K.comp (gamma M R N) (tMor (K.idMor M) (eta N))) = K.idMor (tObj M N)
  s5 : K.comp (eps R) (eta R) = K.idMor R
def TF (K : SkCat) {R : K.Obj} (S : RMStr K R) {A B : K.Obj} (f : K.Hom A B) : K.Hom (S.tObj R A) (S.tObj R B) :=
  S.tMor (K.idMor R) f
def muOf (K : SkCat) {R : K.Obj} (S : RMStr K R) (M : K.Obj) : K.Hom (S.tObj R (S.tObj R M)) (S.tObj R M) :=
  K.comp (S.tMor (S.eps R) (K.idMor M)) (S.gamma R R M)
def hOf (K : SkCat) {R : K.Obj} (S OT : RMStr K R) (w : ∀ M N : K.Obj, K.Hom (OT.tObj M (S.tObj R N)) (S.tObj M N)) (winv : ∀ M N : K.Obj, K.Hom (S.tObj M N) (OT.tObj M (S.tObj R N))) (M N : K.Obj) : K.Hom (S.tObj R (OT.tObj M (S.tObj R N))) (OT.tObj (S.tObj R M) (S.tObj R N)) :=
  K.comp (winv (S.tObj R M) N) (K.comp (S.gamma R M N) (TF K S (w M N)))
def claim_1 : Prop :=
  ∀ (K : SkCat) (R : K.Obj) (S OT : RMStr K R)
    (w : ∀ M N : K.Obj, K.Hom (OT.tObj M (S.tObj R N)) (S.tObj M N))
    (winv : ∀ M N : K.Obj, K.Hom (S.tObj M N) (OT.tObj M (S.tObj R N))),
    (∀ M N : K.Obj, K.comp (winv M N) (w M N) = K.idMor (OT.tObj M (S.tObj R N)) ∧ K.comp (w M N) (winv M N) = K.idMor (S.tObj M N)) →
    (∀ {M M' N N' : K.Obj} (f : K.Hom M M') (g : K.Hom N N'), K.comp (w M' N') (OT.tMor f (TF K S g)) = K.comp (S.tMor f g) (w M N)) →
    (∀ L M N : K.Obj, K.comp (S.tMor (w L M) (K.idMor N)) (K.comp (w (OT.tObj L (S.tObj R M)) N) (K.comp (OT.gamma L (S.tObj R M) (S.tObj R N)) (K.comp (OT.tMor (K.idMor L) (winv (S.tObj R M) N)) (OT.tMor (K.idMor L) (S.gamma R M N))))) = K.comp (S.gamma L M N) (w L (S.tObj M N))) →
    (∀ M : K.Obj, K.comp (S.eps M) (w M R) = K.comp (OT.eps M) (OT.tMor (K.idMor M) (S.eps R))) →
    (∀ M N : K.Obj, K.comp (OT.tMor (K.idMor (S.tObj R M)) (muOf K S N)) (hOf K S OT w winv M (S.tObj R N)) = K.comp (hOf K S OT w winv M N) (TF K S (OT.tMor (K.idMor M) (muOf K S N)))) ∧
    (∀ L M N : K.Obj, K.comp (OT.tMor (hOf K S OT w winv L M) (K.idMor (S.tObj R N))) (K.comp (hOf K S OT w winv (OT.tObj L (S.tObj R M)) N) (K.comp (TF K S (OT.gamma L (S.tObj R M) (S.tObj R N))) (TF K S (OT.tMor (K.idMor L) (hOf K S OT w winv M N))))) = K.comp (OT.gamma (S.tObj R L) (S.tObj R M) (S.tObj R N)) (K.comp (OT.tMor (K.idMor (S.tObj R L)) (hOf K S OT w winv M N)) (hOf K S OT w winv L (OT.tObj M (S.tObj R N))))) ∧
    (∀ M N : K.Obj, K.comp (hOf K S OT w winv M N) (S.eta (OT.tObj M (S.tObj R N))) = OT.tMor (S.eta M) (K.idMor (S.tObj R N))) ∧
    (∀ N : K.Obj, K.comp (OT.tMor (S.eps R) (K.idMor (S.tObj R N))) (K.comp (hOf K S OT w winv R N) (TF K S (OT.eta (S.tObj R N)))) = K.comp (OT.eta (S.tObj R N)) (muOf K S N)) ∧
    (∀ M : K.Obj, K.comp (OT.eps (S.tObj R M)) (K.comp (OT.tMor (K.idMor (S.tObj R M)) (S.eps R)) (hOf K S OT w winv M R)) = K.comp (TF K S (OT.eps M)) (TF K S (OT.tMor (K.idMor M) (S.eps R)))) ∧
    (∀ M N : K.Obj, K.comp (OT.tMor (muOf K S M) (K.idMor (S.tObj R N))) (K.comp (hOf K S OT w winv (S.tObj R M) N) (TF K S (hOf K S OT w winv M N))) = K.comp (hOf K S OT w winv M N) (muOf K S (OT.tObj M (S.tObj R N)))) ∧
    (K.comp (S.eps R) (S.eta R) = K.idMor R)

end Audit.A3451s19
