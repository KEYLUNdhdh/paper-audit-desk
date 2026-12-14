import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s16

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
structure Bimonad {B : BaseCat} {R : B.Obj} (Ot : RMOn B R) where
  Oobj : B.Obj → B.Obj
  Ohom : ∀ {X Y : B.Obj}, B.Hom X Y → B.Hom (Oobj X) (Oobj Y)
  Ohom_id : ∀ X, Ohom (B.id X) = B.id (Oobj X)
  Ohom_comp : ∀ {X Y Z} (f : B.Hom Y Z) (g : B.Hom X Y), Ohom (B.comp f g) = B.comp (Ohom f) (Ohom g)
  omega : ∀ M, B.Hom (Oobj (Oobj M)) (Oobj M)
  iota : ∀ M, B.Hom M (Oobj M)
  monad_assoc : ∀ M, B.comp (omega M) (Ohom (omega M)) = B.comp (omega M) (omega (Oobj M))
  monad_unit_left : ∀ M, B.comp (omega M) (Ohom (iota M)) = B.id (Oobj M)
  monad_unit_right : ∀ M, B.comp (omega M) (iota (Oobj M)) = B.id (Oobj M)
  O2 : ∀ M N, B.Hom (Oobj (Ot.smp M N)) (Ot.smp (Oobj M) (Oobj N))
  O0 : B.Hom (Oobj R) R
  opmon1 : ∀ L M N, B.comp (Ot.gamma (Oobj L) (Oobj M) (Oobj N)) (B.comp (Ot.smpHom (B.id (Oobj L)) (O2 M N)) (O2 L (Ot.smp M N))) = B.comp (Ot.smpHom (O2 L M) (B.id (Oobj N))) (B.comp (O2 (Ot.smp L M) N) (Ohom (Ot.gamma L M N)))
  opmon2 : ∀ N, B.comp (Ot.smpHom O0 (B.id (Oobj N))) (B.comp (O2 R N) (Ohom (Ot.eta N))) = Ot.eta (Oobj N)
  opmon3 : ∀ M, B.comp (Ot.eps (Oobj M)) (B.comp (Ot.smpHom (B.id (Oobj M)) O0) (O2 M R)) = Ohom (Ot.eps M)
  opmon4 : ∀ M N, B.comp (Ot.smpHom (omega M) (omega N)) (B.comp (O2 (Oobj M) (Oobj N)) (Ohom (O2 M N))) = B.comp (O2 M N) (omega (Ot.smp M N))
  opmon5 : B.comp O0 (omega R) = B.comp O0 (Ohom O0)
  opmon6 : ∀ M N, B.comp (O2 M N) (iota (Ot.smp M N)) = Ot.smpHom (iota M) (iota N)
  opmon7 : B.comp O0 (iota R) = B.id R
def dotObj {B : BaseCat} {R : B.Obj} {Ot : RMOn B R} (O : Bimonad Ot) (M N : B.Obj) : B.Obj := Ot.smp M (O.Oobj N)
def dotHom {B : BaseCat} {R : B.Obj} {Ot : RMOn B R} (O : Bimonad Ot) {A B1 C D : B.Obj} (f : B.Hom A B1) (g : B.Hom C D) : B.Hom (dotObj O A C) (dotObj O B1 D) := Ot.smpHom f (O.Ohom g)
def dotGamma {B : BaseCat} {R : B.Obj} {Ot : RMOn B R} (O : Bimonad Ot) (L M N : B.Obj) : B.Hom (dotObj O L (dotObj O M N)) (dotObj O (dotObj O L M) N) :=
  B.comp (Ot.gamma L (O.Oobj M) (O.Oobj N)) (B.comp (Ot.smpHom (B.id L) (Ot.smpHom (B.id (O.Oobj M)) (O.omega N))) (Ot.smpHom (B.id L) (O.O2 M (O.Oobj N))))
def dotEta {B : BaseCat} {R : B.Obj} {Ot : RMOn B R} (O : Bimonad Ot) (M : B.Obj) : B.Hom M (dotObj O R M) :=
  B.comp (Ot.eta (O.Oobj M)) (O.iota M)
def dotEps {B : BaseCat} {R : B.Obj} {Ot : RMOn B R} (O : Bimonad Ot) (M : B.Obj) : B.Hom (dotObj O M R) M :=
  B.comp (Ot.eps M) (Ot.smpHom (B.id M) O.O0)
def dotMu {B : BaseCat} {R : B.Obj} {Ot : RMOn B R} (O : Bimonad Ot) (N : B.Obj) : B.Hom (dotObj O R (dotObj O R N)) (dotObj O R N) :=
  B.comp (dotHom O (dotEps O R) (B.id N)) (dotGamma O R R N)
def claim_1 : Prop :=
  ∀ (B : BaseCat) (R : B.Obj) (Ot : RMOn B R) (O : Bimonad Ot),
    (∀ K L M N, B.comp (dotHom O (dotGamma O K L M) (B.id N)) (B.comp (dotGamma O K (dotObj O L M) N) (dotHom O (B.id K) (dotGamma O L M N))) = B.comp (dotGamma O (dotObj O K L) M N) (dotGamma O K L (dotObj O M N))) ∧
    (∀ M N, B.comp (dotGamma O R M N) (dotEta O (dotObj O M N)) = dotHom O (dotEta O M) (B.id N)) ∧
    (∀ M N, B.comp (dotEps O (dotObj O M N)) (dotGamma O M N R) = dotHom O (B.id M) (dotEps O N)) ∧
    (∀ M N, B.comp (dotHom O (dotEps O M) (B.id N)) (B.comp (dotGamma O M R N) (dotHom O (B.id M) (dotEta O N))) = B.id (dotObj O M N)) ∧
    (B.comp (dotEps O R) (dotEta O R) = B.id R) ∧
    (∀ N, B.comp (dotMu O N) (B.comp (Ot.eta (O.Oobj (dotObj O R N))) (O.Ohom (Ot.eta (O.Oobj N)))) = B.comp (Ot.eta (O.Oobj N)) (O.omega N))

end Audit.A3451s16
