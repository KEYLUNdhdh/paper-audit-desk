import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s16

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
def tvtilde {R : Type} [CommRing R] (I : Ideal R) : (R × R) →+* ((R ⧸ I) × (R ⧸ I)) :=
  RingHom.prodMap (Ideal.Quotient.mk I) (Ideal.Quotient.mk I)
def tutilde {R : Type} [CommRing R] (I : Ideal R) : (R ⧸ I) →+* ((R ⧸ I) × (R ⧸ I)) :=
  (RingHom.id (R ⧸ I)).prod (RingHom.id (R ⧸ I))
def tvptilde {R : Type} [CommRing R] (I : Ideal R) : RJ I →+* (R ⧸ I) :=
  (Ideal.Quotient.mk I).comp (vp I)
def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊤ → I ≠ ⊥ →
    ((tutilde I).comp (tvptilde I) = (tvtilde I).comp (up I)) ∧
    (∀ x y : R, tvtilde I (x, y) = (Ideal.Quotient.mk I x, Ideal.Quotient.mk I y)) ∧
    (∀ q : R ⧸ I, tutilde I q = (q, q)) ∧
    (∀ x : RJ I, tvptilde I x = Ideal.Quotient.mk I (x : R × R).1) ∧
    (∀ (C : Type) [CommRing C] (a : C →+* R × R) (b : C →+* (R ⧸ I)),
      (tvtilde I).comp a = (tutilde I).comp b →
      ∃! φ : C →+* RJ I, (up I).comp φ = a ∧ (tvptilde I).comp φ = b)

end Audit.A3549s16
