import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s13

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
def J1i {R : Type} [CommRing R] (I J : Ideal R) : Ideal (RJ I) :=
  Ideal.comap (vp I) J
def J2i {R : Type} [CommRing R] (I J : Ideal R) : Ideal (RJ I) :=
  Ideal.comap ((RingHom.snd R R).comp (up I)) J
def J0i {R : Type} [CommRing R] (I J : Ideal R) : Ideal (RJ I) :=
  Ideal.span {x : RJ I | ∃ j : R, j ∈ J ∧ (x : R × R) = (j, j)}
def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I J : Ideal R), I ≠ ⊤ → I ≠ ⊥ →
    (J1i I J = Ideal.comap (up I) (Ideal.prod J ⊤)) ∧
    (J1i I J = Ideal.comap (up I) (Ideal.prod J (J ⊔ I))) ∧
    (∀ x : RJ I, x ∈ J1i I J ↔ ∃ j ∈ J, ∃ i ∈ I, (x : R × R) = (j, j + i)) ∧
    (J = I → J1i I J = Ideal.comap (up I) (Ideal.prod I I)) ∧
    (∀ x : RJ I, x ∈ J2i I J ↔ ∃ j ∈ J, ∃ i ∈ I, (x : R × R) = (j + i, j)) ∧
    (J1i I J ⊓ J2i I J = Ideal.comap (up I) (Ideal.prod J J)) ∧
    (∀ x : RJ I, x ∈ J1i I J ⊓ J2i I J ↔
      ∃ j ∈ J, ∃ i ∈ I, i ∈ J ∧ (x : R × R) = (j, j + i)) ∧
    (∀ x : RJ I, x ∈ J1i I J ⊓ J2i I J ↔
      ∃ j₁ ∈ J, ∃ j₂ ∈ J, (x : R × R) = (j₁, j₂) ∧ j₁ - j₂ ∈ I) ∧
    (∀ x : RJ I, x ∈ J0i I J ↔ ∃ j ∈ J, ∃ i ∈ J * I, (x : R × R) = (j, j + i)) ∧
    (J0i I J ≤ J1i I J ⊓ J2i I J) ∧
    ((J1i I J = J2i I J) ↔ I ≤ J) ∧
    (J ⊔ I = ⊤ → J0i I J = J1i I J ⊓ J2i I J) ∧
    (∀ r : R, (∃ x : RJ I, (x : R × R) = (r, r) ∧ x ∈ J1i I J) ↔ r ∈ J) ∧
    (∀ r : R, (∃ x : RJ I, (x : R × R) = (r, r) ∧ x ∈ J2i I J) ↔ r ∈ J) ∧
    (∀ r : R, (∃ x : RJ I, (x : R × R) = (r, r) ∧ x ∈ J0i I J) ↔ r ∈ J) ∧
    (∀ r : R, (∃ x : RJ I, (x : R × R) = (r, r) ∧ x ∈ J1i I J ⊓ J2i I J) ↔ r ∈ J)

end Audit.A3549s13
