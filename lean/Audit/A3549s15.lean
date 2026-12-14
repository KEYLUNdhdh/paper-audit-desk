import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s15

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
def O1i {R : Type} [CommRing R] (I : Ideal R) : Ideal (RJ I) :=
  RingHom.ker (vp I)
def O2i {R : Type} [CommRing R] (I : Ideal R) : Ideal (RJ I) :=
  RingHom.ker ((RingHom.snd R R).comp (up I))
def Contracts {R : Type} [CommRing R] (I : Ideal R) (Q : Ideal (RJ I)) (P : Ideal R) : Prop :=
  ∀ r : R, (∃ x : RJ I, (x : R × R) = (r, r) ∧ x ∈ Q) ↔ r ∈ P
def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊤ → I ≠ ⊥ →
    (Function.Surjective (PrimeSpectrum.comap (up I))) ∧
    (Function.Surjective (PrimeSpectrum.comap (vp I))) ∧
    Nonempty ({p : PrimeSpectrum (R × R) // ¬ Ideal.prod ⊥ I ≤ p.asIdeal} ≃ₜ
      {p : PrimeSpectrum (RJ I) // ¬ O1i I ≤ p.asIdeal}) ∧
    Nonempty ({p : PrimeSpectrum (R × R) // ¬ Ideal.prod I ⊥ ≤ p.asIdeal} ≃ₜ
      {p : PrimeSpectrum (RJ I) // ¬ O2i I ≤ p.asIdeal}) ∧
    Nonempty ({p : PrimeSpectrum (R × R) // ¬ Ideal.prod ⊥ I ≤ p.asIdeal} ≃ₜ
      {p : PrimeSpectrum R // ¬ I ≤ p.asIdeal}) ∧
    Nonempty ({p : PrimeSpectrum (R × R) // ¬ Ideal.prod I ⊥ ≤ p.asIdeal} ≃ₜ
      {p : PrimeSpectrum R // ¬ I ≤ p.asIdeal}) ∧
    (∀ (P : Ideal R) [P.IsPrime], ¬ I ≤ P →
      J1i I P = Ideal.comap (up I) (Ideal.prod P ⊤) ∧
      J2i I P = Ideal.comap (up I) (Ideal.prod ⊤ P) ∧
      Nonempty ((Localization P.primeCompl) ≃+*
        (Localization (Submonoid.comap (vp I) P.primeCompl))) ∧
      Nonempty ((Localization (Submonoid.comap (vp I) P.primeCompl)) ≃+*
        (Localization (Submonoid.comap ((RingHom.snd R R).comp (up I)) P.primeCompl)))) ∧
    Nonempty ({p : PrimeSpectrum (RJ I) // O1i I ≤ p.asIdeal ∧ O2i I ≤ p.asIdeal} ≃ₜ
      {p : PrimeSpectrum R // I ≤ p.asIdeal}) ∧
    (∀ (P : Ideal R) [P.IsPrime], I ≤ P →
      ∀ (Qc : Ideal (RJ I)) [Qc.IsPrime], Contracts I Qc P →
      Qc = J1i I P ∧
      Nonempty ((Localization Qc.primeCompl) ≃+*
        RJ (Ideal.map (algebraMap R (Localization P.primeCompl)) I)))

end Audit.A3549s15
