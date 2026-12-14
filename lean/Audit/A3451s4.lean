import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s4

structure RMSyn where
  Obj : Type
  Hom : Obj → Obj → Type
  R : Obj
  tens : Obj → Obj → Obj
  tensorHom : ∀ {A B C D : Obj}, Hom A B → Hom C D → Hom (tens A C) (tens B D)
  gamma : ∀ A B C : Obj, Hom (tens A (tens B C)) (tens (tens A B) C)
  eta : ∀ A : Obj, Hom A (tens R A)
  eps : ∀ A : Obj, Hom (tens A R) A
  comp : ∀ {A B C : Obj}, Hom B C → Hom A B → Hom A C
  idHom : ∀ A : Obj, Hom A A
  comp_assoc : ∀ {A B C D : Obj} (f : Hom C D) (g : Hom B C) (h : Hom A B), comp f (comp g h) = comp (comp f g) h
  comp_id_left : ∀ {A B : Obj} (f : Hom A B), comp (idHom B) f = f
  comp_id_right : ∀ {A B : Obj} (f : Hom A B), comp f (idHom A) = f
  tensorHom_id : ∀ (A B : Obj), tensorHom (idHom A) (idHom B) = idHom (tens A B)
  tensorHom_comp : ∀ {A B C D E F : Obj} (f : Hom B C) (g : Hom A B) (h : Hom E F) (k : Hom D E), tensorHom (comp f g) (comp h k) = comp (tensorHom f h) (tensorHom g k)
  smc1 : ∀ K L M N : Obj, comp (tensorHom (gamma K L M) (idHom N)) (comp (gamma K (tens L M) N) (tensorHom (idHom K) (gamma L M N))) = comp (gamma (tens K L) M N) (gamma K L (tens M N))
  smc2 : ∀ M N : Obj, comp (gamma R M N) (eta (tens M N)) = tensorHom (eta M) (idHom N)
  smc3 : ∀ M N : Obj, comp (eps (tens M N)) (gamma M N R) = tensorHom (idHom M) (eps N)
  smc4 : ∀ M N : Obj, comp (tensorHom (eps M) (idHom N)) (comp (gamma M R N) (tensorHom (idHom M) (eta N))) = idHom (tens M N)
  smc5 : comp (eps R) (eta R) = idHom R
structure LeftE (S : RMSyn) where
  obj : S.Obj
  act : S.Hom S.R S.R → S.Hom obj obj
  act_id : act (S.idHom S.R) = S.idHom obj
  act_comp : ∀ r s : S.Hom S.R S.R, act (S.comp s r) = S.comp (act s) (act r)
def rhoPair (S : RMSyn) (A B : S.Obj) (r : S.Hom S.R S.R) : S.Hom (S.tens A B) (S.tens A B) :=
  S.comp (S.tensorHom (S.eps A) (S.idHom B)) (S.comp (S.gamma A S.R B) (S.comp (S.tensorHom (S.idHom A) (S.tensorHom r (S.idHom B))) (S.tensorHom (S.idHom A) (S.eta B))))
def muS (S : RMSyn) (M : S.Obj) : S.Hom (S.tens S.R (S.tens S.R M)) (S.tens S.R M) :=
  S.comp (S.tensorHom (S.eps S.R) (S.idHom M)) (S.gamma S.R S.R M)
def deltaS (S : RMSyn) (M : S.Obj) : S.Hom (S.tens M S.R) (S.tens (S.tens M S.R) S.R) :=
  S.comp (S.gamma M S.R S.R) (S.tensorHom (S.idHom M) (S.eta S.R))
def lamL1 (S : RMSyn) (L M N : LeftE S) (r : S.Hom S.R S.R) : S.Hom (S.tens L.obj (S.tens M.obj N.obj)) (S.tens L.obj (S.tens M.obj N.obj)) :=
  S.tensorHom (L.act r) (S.idHom (S.tens M.obj N.obj))
def lamL2 (S : RMSyn) (L M N : LeftE S) (r : S.Hom S.R S.R) : S.Hom (S.tens L.obj (S.tens M.obj N.obj)) (S.tens L.obj (S.tens M.obj N.obj)) :=
  S.tensorHom (S.idHom L.obj) (S.tensorHom (M.act r) (S.idHom N.obj))
def lamL3 (S : RMSyn) (L M N : LeftE S) (r : S.Hom S.R S.R) : S.Hom (S.tens L.obj (S.tens M.obj N.obj)) (S.tens L.obj (S.tens M.obj N.obj)) :=
  S.tensorHom (S.idHom L.obj) (S.tensorHom (S.idHom M.obj) (N.act r))
def lamR1 (S : RMSyn) (L M N : LeftE S) (r : S.Hom S.R S.R) : S.Hom (S.tens (S.tens L.obj M.obj) N.obj) (S.tens (S.tens L.obj M.obj) N.obj) :=
  S.tensorHom (S.tensorHom (L.act r) (S.idHom M.obj)) (S.idHom N.obj)
def lamR2 (S : RMSyn) (L M N : LeftE S) (r : S.Hom S.R S.R) : S.Hom (S.tens (S.tens L.obj M.obj) N.obj) (S.tens (S.tens L.obj M.obj) N.obj) :=
  S.tensorHom (S.tensorHom (S.idHom L.obj) (M.act r)) (S.idHom N.obj)
def lamR3 (S : RMSyn) (L M N : LeftE S) (r : S.Hom S.R S.R) : S.Hom (S.tens (S.tens L.obj M.obj) N.obj) (S.tens (S.tens L.obj M.obj) N.obj) :=
  S.tensorHom (S.tensorHom (S.idHom L.obj) (S.idHom M.obj)) (N.act r)
def claim_1 : Prop :=
  ∀ (S : RMSyn) (L M N : LeftE S) (r : S.Hom S.R S.R),
    S.comp (lamR1 S L M N r) (S.gamma L.obj M.obj N.obj) = S.comp (S.gamma L.obj M.obj N.obj) (lamL1 S L M N r) ∧
    S.comp (lamR2 S L M N r) (S.gamma L.obj M.obj N.obj) = S.comp (S.gamma L.obj M.obj N.obj) (lamL2 S L M N r) ∧
    S.comp (lamR3 S L M N r) (S.gamma L.obj M.obj N.obj) = S.comp (S.gamma L.obj M.obj N.obj) (lamL3 S L M N r) ∧
    S.comp (S.tensorHom (S.idHom S.R) (N.act r)) (S.eta N.obj) = S.comp (S.eta N.obj) (N.act r) ∧
    S.comp (S.eps L.obj) (S.tensorHom (L.act r) (S.idHom S.R)) = S.comp (L.act r) (S.eps L.obj) ∧
    S.comp (S.tensorHom r (S.idHom N.obj)) (muS S N.obj) = S.comp (muS S N.obj) (S.tensorHom r (S.idHom (S.tens S.R N.obj))) ∧
    S.comp (S.tensorHom (S.idHom S.R) (N.act r)) (muS S N.obj) = S.comp (muS S N.obj) (S.tensorHom (S.idHom S.R) (S.tensorHom (S.idHom S.R) (N.act r))) ∧
    S.comp (S.tensorHom (S.idHom (S.tens L.obj S.R)) r) (deltaS S L.obj) = S.comp (deltaS S L.obj) (S.tensorHom (S.idHom L.obj) r) ∧
    S.comp (S.tensorHom (S.tensorHom (L.act r) (S.idHom S.R)) (S.idHom S.R)) (deltaS S L.obj) = S.comp (deltaS S L.obj) (S.tensorHom (L.act r) (S.idHom S.R))
    ∧
    (∀ (A B C : S.Obj) (r : S.Hom S.R S.R),
      S.comp (S.tensorHom (rhoPair S A B r) (S.idHom C)) (S.gamma A B C) = S.comp (S.gamma A B C) (rhoPair S A (S.tens B C) r) ∧
      S.comp (rhoPair S (S.tens A B) C r) (S.gamma A B C) = S.comp (S.gamma A B C) (S.tensorHom (S.idHom A) (rhoPair S B C r)) ∧
      S.comp (rhoPair S S.R C r) (S.eta C) = S.comp (S.tensorHom r (S.idHom C)) (S.eta C) ∧
      S.comp (S.eps A) (rhoPair S A S.R r) = S.comp (S.eps A) (S.tensorHom (S.idHom A) r) ∧
      S.comp (rhoPair S S.R C r) (muS S C) = S.comp (muS S C) (S.tensorHom (S.idHom S.R) (rhoPair S S.R C r)) ∧
      S.comp (S.tensorHom (rhoPair S A S.R r) (S.idHom S.R)) (deltaS S A) = S.comp (deltaS S A) (rhoPair S A S.R r) ∧
      S.comp (muS S C) (rhoPair S S.R (S.tens S.R C) r) = S.comp (muS S C) (S.tensorHom (S.idHom S.R) (S.tensorHom r (S.idHom C))) ∧
      S.comp (rhoPair S (S.tens A S.R) S.R r) (deltaS S A) = S.comp (S.tensorHom (S.tensorHom (S.idHom A) r) (S.idHom S.R)) (deltaS S A))

end Audit.A3451s4
