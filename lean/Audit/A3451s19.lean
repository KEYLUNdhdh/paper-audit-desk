import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s19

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
def tHom {B : BaseCat} {R : B.Obj} (S : RMOn B R) {X Y : B.Obj} (f : B.Hom X Y) : B.Hom (S.smp R X) (S.smp R Y) :=
  S.smpHom (B.id R) f
structure WData {B : BaseCat} {R : B.Obj} (Ot Sm : RMOn B R) where
  w : ∀ M N, B.Hom (Ot.smp M (Sm.smp R N)) (Sm.smp M N)
  winv : ∀ M N, B.Hom (Sm.smp M N) (Ot.smp M (Sm.smp R N))
  w_left : ∀ M N, B.comp (winv M N) (w M N) = B.id (Ot.smp M (Sm.smp R N))
  w_right : ∀ M N, B.comp (w M N) (winv M N) = B.id (Sm.smp M N)
  w_nat : ∀ {M M2 N N2 : B.Obj} (f : B.Hom M M2) (g : B.Hom N N2), B.comp (Sm.smpHom f g) (w M N) = B.comp (w M2 N2) (Ot.smpHom f (Sm.smpHom (B.id R) g))
  spec : ∀ L M N, B.comp (Sm.smpHom (w L M) (B.id N)) (B.comp (w (Ot.smp L (Sm.smp R M)) N) (B.comp (Ot.gamma L (Sm.smp R M) (Sm.smp R N)) (B.comp (Ot.smpHom (B.id L) (winv (Sm.smp R M) N)) (Ot.smpHom (B.id L) (Sm.gamma R M N))))) = B.comp (Sm.gamma L M N) (w L (Sm.smp M N))
  tet : ∀ M, B.comp (Sm.eps M) (w M R) = B.comp (Ot.eps M) (Ot.smpHom (B.id M) (Sm.eps R))
def hOf {B : BaseCat} {R : B.Obj} {Ot Sm : RMOn B R} (W : WData Ot Sm) (M N : B.Obj) :
    B.Hom (Sm.smp R (Ot.smp M (Sm.smp R N))) (Ot.smp (Sm.smp R M) (Sm.smp R N)) :=
  B.comp (W.winv (Sm.smp R M) N) (B.comp (Sm.gamma R M N) (tHom Sm (W.w M N)))
def claim_1 : Prop :=
  ∀ (B : BaseCat) (R : B.Obj) (Ot Sm : RMOn B R) (W : WData Ot Sm),
    (∀ M N, B.comp (Ot.smpHom (B.id (Sm.smp R M)) (muOf Sm N)) (hOf W M (Sm.smp R N)) = B.comp (hOf W M N) (tHom Sm (Ot.smpHom (B.id M) (muOf Sm N)))) ∧
    (∀ L M N, B.comp (Ot.smpHom (hOf W L M) (B.id (Sm.smp R N))) (B.comp (hOf W (Ot.smp L (Sm.smp R M)) N) (B.comp (tHom Sm (Ot.gamma L (Sm.smp R M) (Sm.smp R N))) (tHom Sm (Ot.smpHom (B.id L) (hOf W M N))))) = B.comp (Ot.gamma (Sm.smp R L) (Sm.smp R M) (Sm.smp R N)) (B.comp (Ot.smpHom (B.id (Sm.smp R L)) (hOf W M N)) (hOf W L (Ot.smp M (Sm.smp R N))))) ∧
    (∀ M N, B.comp (hOf W M N) (Sm.eta (Ot.smp M (Sm.smp R N))) = Ot.smpHom (Sm.eta M) (B.id (Sm.smp R N))) ∧
    (∀ N, B.comp (Ot.smpHom (Sm.eps R) (B.id (Sm.smp R N))) (B.comp (hOf W R N) (tHom Sm (Ot.eta (Sm.smp R N)))) = B.comp (Ot.eta (Sm.smp R N)) (muOf Sm N)) ∧
    (∀ M, B.comp (Ot.eps (Sm.smp R M)) (B.comp (Ot.smpHom (B.id (Sm.smp R M)) (Sm.eps R)) (hOf W M R)) = B.comp (tHom Sm (Ot.eps M)) (tHom Sm (Ot.smpHom (B.id M) (Sm.eps R)))) ∧
    (∀ M N, B.comp (Ot.smpHom (muOf Sm M) (B.id (Sm.smp R N))) (B.comp (hOf W (Sm.smp R M) N) (tHom Sm (hOf W M N))) = B.comp (hOf W M N) (muOf Sm (Ot.smp M (Sm.smp R N)))) ∧
    (B.comp (Sm.eps R) (Sm.eta R) = B.id R)

end Audit.A3451s19
