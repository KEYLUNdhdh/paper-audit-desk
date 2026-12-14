import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s18

def amalgamSubring {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (E : Ideal S) : Subring (R × S) where
  carrier := {p : R × S | ∃ r : R, ∃ e : S, e ∈ E ∧ p = (r, φ r + e)}
  one_mem' := by
    refine ⟨1, 0, E.zero_mem, ?_⟩
    apply Prod.ext <;> simp
  mul_mem' := by
    rintro _ _ ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    refine ⟨r * s, φ r * f + φ s * e + e * f, ?_, ?_⟩
    · have h1 : φ r * f ∈ E := by simpa [smul_eq_mul] using E.smul_mem (φ r) hf
      have h2 : φ s * e ∈ E := by simpa [smul_eq_mul] using E.smul_mem (φ s) he
      have h3 : e * f ∈ E := by simpa [smul_eq_mul] using E.smul_mem e hf
      exact E.add_mem (E.add_mem h1 h2) h3
    · apply Prod.ext
      · simp
      · simp only [Prod.snd_mul, map_mul]
        ring
  zero_mem' := by
    refine ⟨0, 0, E.zero_mem, ?_⟩
    apply Prod.ext <;> simp
  add_mem' := by
    rintro _ _ ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    refine ⟨r + s, e + f, E.add_mem he hf, ?_⟩
    apply Prod.ext
    · simp
    · simp only [Prod.snd_add, map_add]
      ring
  neg_mem' := by
    rintro _ ⟨r, e, he, rfl⟩
    refine ⟨-r, -e, E.neg_mem he, ?_⟩
    apply Prod.ext
    · simp
    · simp only [Prod.snd_neg, map_neg]
      ring

abbrev AmalgamRing {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (E : Ideal S) : Type :=
  ↥(amalgamSubring φ E)

def amalgamV {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (E : Ideal S) :
    AmalgamRing φ E →+* R :=
  (RingHom.fst R S).comp (amalgamSubring φ E).subtype

def claim_1 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (E : Ideal S),
    Function.Injective φ →
    (∀ s : S, ∃ r : R, ∃ e : S, e ∈ E ∧ s = φ r + e) →
    Function.Surjective (PrimeSpectrum.comap (amalgamSubring φ E).subtype) ∧
    (∃ h : Homeomorph {Q : PrimeSpectrum (R × S) // ¬ Ideal.prod ⊥ E ≤ Q.asIdeal}
        {P : PrimeSpectrum (AmalgamRing φ E) // ¬ RingHom.ker (amalgamV φ E) ≤ P.asIdeal},
      ∀ Q, (h Q).1 = PrimeSpectrum.comap (amalgamSubring φ E).subtype Q.1) ∧
    (∀ Q : PrimeSpectrum (R × S), ¬ Ideal.prod ⊥ E ≤ Q.asIdeal →
      Nonempty (Localization.AtPrime (PrimeSpectrum.comap (amalgamSubring φ E).subtype Q).asIdeal ≃+* Localization.AtPrime Q.asIdeal)) ∧
    (∃ h : Homeomorph (PrimeSpectrum R)
        {P : PrimeSpectrum (AmalgamRing φ E) // RingHom.ker (amalgamV φ E) ≤ P.asIdeal},
      ∀ P, (h P).1 = PrimeSpectrum.comap (amalgamV φ E) P) ∧
    (∀ P : PrimeSpectrum (AmalgamRing φ E), RingHom.ker (amalgamV φ E) ≤ P.asIdeal →
      Nonempty ((AmalgamRing φ E) ⧸ P.asIdeal ≃+* R ⧸ Ideal.map (amalgamV φ E) P.asIdeal))

end Audit.A3549s18
