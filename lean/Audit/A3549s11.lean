import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s11

def vhom {R : Type} [CommRing R] (I : Ideal R) : (R × R) →+* (R × (R ⧸ I)) :=
  (RingHom.fst R R).prod ((Ideal.Quotient.mk I).comp (RingHom.snd R R))
def uhom {R : Type} [CommRing R] (I : Ideal R) : R →+* (R × (R ⧸ I)) :=
  (RingHom.id R).prod (Ideal.Quotient.mk I)
def RJsub {R : Type} [CommRing R] (I : Ideal R) : Subring (R × R) :=
  Subring.comap (vhom I) (RingHom.range (uhom I))
abbrev RJ {R : Type} [CommRing R] (I : Ideal R) := ↥(RJsub I)
def vp {R : Type} [CommRing R] (I : Ideal R) : RJ I →+* R :=
  (RingHom.fst R R).comp (RJsub I).subtype
def up {R : Type} [CommRing R] (I : Ideal R) : RJ I →+* R × R :=
  (RJsub I).subtype
def O1i {R : Type} [CommRing R] (I : Ideal R) : Ideal (RJ I) :=
  RingHom.ker (vp I)
def O2i {R : Type} [CommRing R] (I : Ideal R) : Ideal (RJ I) :=
  RingHom.ker ((RingHom.snd R R).comp (up I))
def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊤ → I ≠ ⊥ →
    ((uhom I).comp (vp I) = (vhom I).comp (up I)) ∧
    (∀ (C : Type) [CommRing C] (a : C →+* R × R) (b : C →+* R),
      (vhom I).comp a = (uhom I).comp b →
      ∃! φ : C →+* RJ I, (up I).comp φ = a ∧ (vp I).comp φ = b) ∧
    (O1i I = Ideal.comap (up I) (Ideal.prod ⊥ I)) ∧
    (RingHom.ker (vhom I) = Ideal.prod ⊥ I) ∧
    (O2i I = Ideal.comap (up I) (Ideal.prod I ⊥)) ∧
    (∀ x : RJ I, x ∈ O1i I ↔ (x : R × R) ∈ Ideal.prod ⊥ I) ∧
    (∀ x : RJ I, x ∈ O2i I ↔ (x : R × R) ∈ Ideal.prod I ⊥) ∧
    Nonempty ((RJ I ⧸ O1i I) ≃+* R) ∧
    Nonempty ((RJ I ⧸ O2i I) ≃+* R) ∧
    (IsDomain R → IsReduced (RJ I) ∧
      ∀ Q : Ideal (RJ I), Q.IsPrime →
        (∀ J : Ideal (RJ I), J.IsPrime → J ≤ Q → J = Q) →
        Q = O1i I ∨ Q = O2i I)

end Audit.A3549s11
