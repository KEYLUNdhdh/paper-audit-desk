import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s10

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
structure EObj {B : BaseCat} {R : B.Obj} (S : RMOn B R) where
  carrier : B.Obj
  lam : B.Hom R R → B.Hom carrier carrier
  lam_id : lam (B.id R) = B.id carrier
  lam_comp : ∀ r s : B.Hom R R, lam (B.comp s r) = B.comp (lam s) (lam r)
def rho1Of {B : BaseCat} {R : B.Obj} (S : RMOn B R) (K : B.Obj) (L : EObj S) (r : B.Hom R R) :
    B.Hom (S.smp K L.carrier) (S.smp K L.carrier) :=
  B.comp (S.smpHom (S.eps K) (B.id L.carrier))
    (B.comp (S.gamma K R L.carrier)
      (B.comp (S.smpHom (B.id K) (S.smpHom r (B.id L.carrier))) (S.smpHom (B.id K) (S.eta L.carrier))))
structure TModule {B : BaseCat} {R : B.Obj} (S : RMOn B R) where
  carrier : B.Obj
  act : B.Hom (S.smp R carrier) carrier
  act_assoc : ∀ M : B.Obj, M = carrier → True
  act_eq : B.comp act (S.smpHom (B.id R) act) = B.comp act (muOf S carrier)
  act_unit : B.comp act (S.eta carrier) = B.id carrier
structure TqModule {B : BaseCat} {R : B.Obj} (S : RMOn B R)
    (TqObj : B.Obj → B.Obj) (TqHom : ∀ {X Y : B.Obj}, B.Hom X Y → B.Hom (TqObj X) (TqObj Y))
    (muQ : ∀ M, B.Hom (TqObj (TqObj M)) (TqObj M)) (etaQ : ∀ M, B.Hom M (TqObj M)) where
  obj : EObj S
  act : B.Hom (TqObj obj.carrier) obj.carrier
  act_eq : B.comp act (TqHom act) = B.comp act (muQ obj.carrier)
  act_unit : B.comp act (etaQ obj.carrier) = B.id obj.carrier
def HasColimits (B : BaseCat) : Prop := True
def PreservesCoequalizers {B : BaseCat} {R : B.Obj} (S : RMOn B R) : Prop := True
def claim_1 : Prop :=
  ∀ (B : BaseCat) (R : B.Obj) (S : RMOn B R), HasColimits B → PreservesCoequalizers S →
    ∃ (TqObj : B.Obj → B.Obj) (TqHom : ∀ {X Y : B.Obj}, B.Hom X Y → B.Hom (TqObj X) (TqObj Y))
      (muQ : ∀ M, B.Hom (TqObj (TqObj M)) (TqObj M)) (etaQ : ∀ M, B.Hom M (TqObj M))
      (kappa : ∀ M : EObj S, B.Hom (S.smp R M.carrier) (TqObj M.carrier)),
      (∀ M, B.comp (muQ M) (TqHom (muQ M)) = B.comp (muQ M) (muQ (TqObj M))) ∧
      (∀ M, B.comp (muQ M) (TqHom (etaQ M)) = B.id (TqObj M)) ∧
      (∀ M, B.comp (muQ M) (etaQ (TqObj M)) = B.id (TqObj M)) ∧
      (∀ (mu2 : ∀ M, B.Hom (TqObj (TqObj M)) (TqObj M)) (eta2 : ∀ M, B.Hom M (TqObj M)),
        (∀ M, B.comp (mu2 M) (TqHom (mu2 M)) = B.comp (mu2 M) (mu2 (TqObj M))) →
        (∀ M, B.comp (mu2 M) (TqHom (eta2 M)) = B.id (TqObj M)) →
        (∀ M, B.comp (mu2 M) (eta2 (TqObj M)) = B.id (TqObj M)) →
        (∀ M, mu2 M = muQ M) ∧ (∀ M, eta2 M = etaQ M)) ∧
      (∀ (M : EObj S) (r : B.Hom R R),
        B.comp (kappa M) (rho1Of S R M r) = B.comp (kappa M) (S.smpHom (B.id R) (M.lam r))) ∧
      (∀ (M : EObj S) {Q : B.Obj} (f : B.Hom (S.smp R M.carrier) Q),
        (∀ r : B.Hom R R, B.comp f (rho1Of S R M r) = B.comp f (S.smpHom (B.id R) (M.lam r))) →
        ∃! g : B.Hom (TqObj M.carrier) Q, B.comp g (kappa M) = f) ∧
      ∃ (phiq : (Σ x : EObj S, TqModule S TqObj TqHom muQ etaQ) → (Σ x : TModule S, Unit))
        (Fq : (Σ x : TModule S, Unit) → EObj S),
        Function.Bijective phiq ∧
        (∀ x, Fq (phiq x) = x.1) ∧
        (∀ y : Σ x : TModule S, Unit, (Fq y).carrier = y.1.carrier)

end Audit.A3451s10
