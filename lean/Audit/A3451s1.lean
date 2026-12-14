import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s1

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
def chiOf {B : BaseCat} {R : B.Obj} (S : RMOn B R) (M : B.Obj) : B.Hom (S.smp R (S.smp M R)) (S.smp (S.smp R M) R) :=
  S.gamma R M R
def claim_1 : Prop :=
  ∀ (B : BaseCat) (R : B.Obj) (S : RMOn B R),
    (∀ M, B.comp (muOf S M) (S.smpHom (B.id R) (muOf S M)) = B.comp (muOf S M) (muOf S (S.smp R M))) ∧
    (∀ M, B.comp (muOf S M) (S.smpHom (B.id R) (S.eta M)) = B.id (S.smp R M)) ∧
    (∀ M, B.comp (muOf S M) (S.eta (S.smp R M)) = B.id (S.smp R M)) ∧
    (∀ M, B.comp (S.smpHom (deltaOf S M) (B.id R)) (deltaOf S M) = B.comp (deltaOf S (S.smp M R)) (deltaOf S M)) ∧
    (∀ M, B.comp (S.eps (S.smp M R)) (deltaOf S M) = B.id (S.smp M R)) ∧
    (∀ M, B.comp (S.smpHom (S.eps M) (B.id R)) (deltaOf S M) = B.id (S.smp M R)) ∧
    (∀ M, B.comp (S.smpHom (muOf S M) (B.id R)) (B.comp (chiOf S (S.smp R M)) (S.smpHom (B.id R) (chiOf S M))) = B.comp (chiOf S M) (muOf S (S.smp M R))) ∧
    (∀ M, B.comp (S.smpHom (chiOf S M) (B.id R)) (B.comp (chiOf S (S.smp M R)) (S.smpHom (B.id R) (deltaOf S M))) = B.comp (deltaOf S (S.smp R M)) (chiOf S M)) ∧
    (∀ M, B.comp (chiOf S M) (S.eta (S.smp M R)) = S.smpHom (S.eta M) (B.id R)) ∧
    (∀ M, B.comp (S.eps (S.smp R M)) (chiOf S M) = S.smpHom (B.id R) (S.eps M))

end Audit.A3451s1
