import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s14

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
def O1i {R : Type} [CommRing R] (I : Ideal R) : Ideal (RJ I) :=
  RingHom.ker (vp I)
def Contracts {R : Type} [CommRing R] (I : Ideal R) (Q : Ideal (RJ I)) (P : Ideal R) : Prop :=
  ∀ r : R, (∃ x : RJ I, (x : R × R) = (r, r) ∧ x ∈ Q) ↔ r ∈ P
def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊤ → I ≠ ⊥ →
    (∀ (P : Ideal R) [P.IsPrime],
      (J1i I P).IsPrime ∧ (J2i I P).IsPrime ∧
      Contracts I (J1i I P) P ∧ Contracts I (J2i I P) P ∧
      (∀ Q : Ideal (RJ I), Q.IsPrime → Contracts I Q P → Q = J1i I P ∨ Q = J2i I P) ∧
      (I ≤ P → J1i I P = J2i I P ∧ J1i I P = J1i I P ⊓ J2i I P ∧
        J1i I P ⊓ J2i I P = Ideal.radical (J0i I P) ∧
        Nonempty ((R ⧸ P) ≃+* (RJ I ⧸ (J1i I P ⊓ J2i I P)))) ∧
      (¬ I ≤ P → J1i I P ≠ J2i I P ∧
        J1i I P ⊓ J2i I P = Ideal.radical (J0i I P) ∧
        Nonempty ((R ⧸ P) ≃+* (RJ I ⧸ J1i I P)) ∧
        Nonempty ((R ⧸ P) ≃+* (RJ I ⧸ J2i I P)))) ∧
    (∀ (P : Ideal R) [P.IsPrime] [P.IsMaximal],
      (J1i I P).IsMaximal ∧ (J2i I P).IsMaximal) ∧
    (∀ (M : Ideal R), M.IsMaximal → (∀ Q : Ideal R, Q.IsMaximal → Q = M) →
      IsLocalRing R → IsLocalRing (RJ I) ∧
      Ideal.radical (J0i I M) = J1i I M ∧ (J1i I M).IsMaximal) ∧
    (IsReduced R ↔ IsReduced (RJ I)) ∧
    (∀ (Qc : Ideal (RJ I)) [Qc.IsPrime] (P : Ideal R) [P.IsPrime],
      Contracts I Qc P → ¬ O1i I ≤ Qc → ¬ I ≤ P →
      Qc = J2i I P ∧ Qc = Ideal.comap (up I) (Ideal.prod ⊤ P) ∧
      (∀ x : RJ I, x ∈ Qc ↔ ∃ p ∈ P, ∃ i ∈ I, (x : R × R) = (p + i, p)) ∧
      Nonempty ((Localization Qc.primeCompl) ≃+* (Localization P.primeCompl))) ∧
    (∀ (Qc : Ideal (RJ I)) [Qc.IsPrime] (P : Ideal R) [P.IsPrime],
      Contracts I Qc P → O1i I ≤ Qc → Qc = Ideal.comap (vp I) P ∧
      (I ≤ P → Qc = J1i I P ∧ Qc = J2i I P) ∧
      (¬ I ≤ P → Qc = J1i I P ∧ Qc ≠ J2i I P) ∧
      (∀ x : RJ I, x ∈ Qc ↔ ∃ p ∈ P, ∃ i ∈ I, (x : R × R) = (p, p + i)) ∧
      Nonempty ((RJ I ⧸ Qc) ≃+* (R ⧸ P)))

end Audit.A3549s14
