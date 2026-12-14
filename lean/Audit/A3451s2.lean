import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s2

structure BaseCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  comp_assoc : ∀ {W X Y Z} (f : Hom Y Z) (g : Hom X Y) (h : Hom W X), comp f (comp g h) = comp (comp f g) h
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
structure RMOn (B : BaseCat) (R : B.Obj) where
  smp : B.Obj → B.Obj → B.Obj
  smpHom : ∀ {A B1 C D}, B.Hom A B1 → B.Hom C D → B.Hom (smp A C) (smp B1 D)
  smpHom_id : ∀ X Y, smpHom (B.id X) (B.id Y) = B.id (smp X Y)
  smpHom_comp : ∀ {A B1 C D E F} (f : B.Hom B1 C) (g : B.Hom A B1) (h : B.Hom E F) (k : B.Hom D E), smpHom (B.comp f g) (B.comp h k) = B.comp (smpHom f h) (smpHom g k)
  gamma : ∀ L M N, B.Hom (smp L (smp M N)) (smp (smp L M) N)
  eta : ∀ M, B.Hom M (smp R M)
  eps : ∀ M, B.Hom (smp M R) M
  ax1 : ∀ K L M N, B.comp (smpHom (gamma K L M) (B.id N)) (B.comp (gamma K (smp L M) N) (smpHom (B.id K) (gamma L M N))) = B.comp (gamma (smp K L) M N) (gamma K L (smp M N))
  ax2 : ∀ M N, B.comp (gamma R M N) (eta (smp M N)) = smpHom (eta M) (B.id N)
  ax3 : ∀ M N, B.comp (eps (smp M N)) (gamma M N R) = smpHom (B.id M) (eps N)
  ax4 : ∀ M N, B.comp (smpHom (eps M) (B.id N)) (B.comp (gamma M R N) (smpHom (B.id M) (eta N))) = B.id (smp M N)
  ax5 : B.comp (eps R) (eta R) = B.id R
def muOf {B : BaseCat} {R : B.Obj} (S : RMOn B R) (M : B.Obj) : B.Hom (S.smp R (S.smp R M)) (S.smp R M) :=
  B.comp (S.smpHom (S.eps R) (B.id M)) (S.gamma R R M)
def deltaOf {B : BaseCat} {R : B.Obj} (S : RMOn B R) (M : B.Obj) : B.Hom (S.smp M R) (S.smp (S.smp M R) R) :=
  B.comp (S.gamma M R R) (S.smpHom (B.id M) (S.eta R))
structure RMFunctor {B1 B2 : BaseCat} {R1 : B1.Obj} {R2 : B2.Obj} (S1 : RMOn B1 R1) (S2 : RMOn B2 R2) where
  Fobj : B1.Obj → B2.Obj
  Fhom : ∀ {X Y : B1.Obj}, B1.Hom X Y → B2.Hom (Fobj X) (Fobj Y)
  Fhom_id : ∀ X, Fhom (B1.id X) = B2.id (Fobj X)
  Fhom_comp : ∀ {X Y Z} (f : B1.Hom Y Z) (g : B1.Hom X Y), Fhom (B1.comp f g) = B2.comp (Fhom f) (Fhom g)
  F0 : B2.Hom R2 (Fobj R1)
  F2 : ∀ X Y, B2.Hom (S2.smp (Fobj X) (Fobj Y)) (Fobj (S1.smp X Y))
  F2_nat : ∀ {X X2 Y Y2} (f : B1.Hom X X2) (g : B1.Hom Y Y2), B2.comp (Fhom (S1.smpHom f g)) (F2 X Y) = B2.comp (F2 X2 Y2) (S2.smpHom (Fhom f) (Fhom g))
  ax1 : ∀ X Y Z, B2.comp (Fhom (S1.gamma X Y Z)) (B2.comp (F2 X (S1.smp Y Z)) (S2.smpHom (B2.id (Fobj X)) (F2 Y Z))) = B2.comp (F2 (S1.smp X Y) Z) (B2.comp (S2.smpHom (F2 X Y) (B2.id (Fobj Z))) (S2.gamma (Fobj X) (Fobj Y) (Fobj Z)))
  ax2 : ∀ X, B2.comp (F2 R1 X) (B2.comp (S2.smpHom F0 (B2.id (Fobj X))) (S2.eta (Fobj X))) = Fhom (S1.eta X)
  ax3 : ∀ X, B2.comp (Fhom (S1.eps X)) (B2.comp (F2 X R1) (S2.smpHom (B2.id (Fobj X)) F0)) = S2.eps (Fobj X)
structure RMOpFunctor {B1 B2 : BaseCat} {R1 : B1.Obj} {R2 : B2.Obj} (S1 : RMOn B1 R1) (S2 : RMOn B2 R2) where
  Fobj : B1.Obj → B2.Obj
  Fhom : ∀ {X Y : B1.Obj}, B1.Hom X Y → B2.Hom (Fobj X) (Fobj Y)
  Fhom_id : ∀ X, Fhom (B1.id X) = B2.id (Fobj X)
  Fhom_comp : ∀ {X Y Z} (f : B1.Hom Y Z) (g : B1.Hom X Y), Fhom (B1.comp f g) = B2.comp (Fhom f) (Fhom g)
  F0op : B2.Hom (Fobj R1) R2
  F2op : ∀ X Y, B2.Hom (Fobj (S1.smp X Y)) (S2.smp (Fobj X) (Fobj Y))
  F2op_nat : ∀ {X X2 Y Y2} (f : B1.Hom X X2) (g : B1.Hom Y Y2), B2.comp (S2.smpHom (Fhom f) (Fhom g)) (F2op X Y) = B2.comp (F2op X2 Y2) (Fhom (S1.smpHom f g))
def phiOf {B1 B2 : BaseCat} {R1 : B1.Obj} {R2 : B2.Obj} {S1 : RMOn B1 R1} {S2 : RMOn B2 R2} (F : RMFunctor S1 S2) (M : B1.Obj) :
    B2.Hom (S2.smp R2 (F.Fobj M)) (F.Fobj (S1.smp R1 M)) :=
  B2.comp (F.F2 R1 M) (S2.smpHom F.F0 (B2.id (F.Fobj M)))
def psiOf {B1 B2 : BaseCat} {R1 : B1.Obj} {R2 : B2.Obj} {S1 : RMOn B1 R1} {S2 : RMOn B2 R2} (F : RMOpFunctor S1 S2) (M : B1.Obj) :
    B2.Hom (F.Fobj (S1.smp M R1)) (S2.smp (F.Fobj M) R2) :=
  B2.comp (S2.smpHom (B2.id (F.Fobj M)) F.F0op) (F.F2op M R1)
def claim_1 : Prop :=
  (∀ (B1 B2 : BaseCat) (R1 : B1.Obj) (R2 : B2.Obj) (S1 : RMOn B1 R1) (S2 : RMOn B2 R2) (F : RMFunctor S1 S2),
    (∀ M, B2.comp (F.Fhom (muOf S1 M)) (B2.comp (phiOf F (S1.smp R1 M)) (S2.smpHom (B2.id R2) (phiOf F M))) = B2.comp (phiOf F M) (muOf S2 (F.Fobj M))) ∧
    (∀ M, F.Fhom (S1.eta M) = B2.comp (phiOf F M) (S2.eta (F.Fobj M)))) ∧
  (∀ (B1 B2 : BaseCat) (R1 : B1.Obj) (R2 : B2.Obj) (S1 : RMOn B1 R1) (S2 : RMOn B2 R2) (F : RMOpFunctor S1 S2),
    (∀ M, B2.comp (S2.eps (F.Fobj M)) (psiOf F M) = F.Fhom (S1.eps M)) ∧
    (∀ M, B2.comp (deltaOf S2 (F.Fobj M)) (psiOf F M) = B2.comp (S2.smpHom (psiOf F M) (B2.id R2)) (B2.comp (psiOf F (S1.smp M R1)) (F.Fhom (deltaOf S1 M)))))

end Audit.A3451s2
