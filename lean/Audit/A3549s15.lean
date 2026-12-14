import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s15

def AJsub (R : Type*) [CommRing R] (I : Ideal R) : Subring (R × R) where
  carrier := {p | ∃ r : R, ∃ i : R, i ∈ I ∧ p = (r, r + i)}
  mul_mem' := by
    intro p q hp hq
    obtain ⟨r, i, hi, rfl⟩ := hp
    obtain ⟨s, j, hj, rfl⟩ := hq
    refine ⟨r * s, r * j + s * i + i * j, ?_, ?_⟩
    · exact add_mem (add_mem (Ideal.mul_mem_left I r hj) (Ideal.mul_mem_left I s hi))
        (Ideal.mul_mem_left I i hj)
    · ext <;> simp <;> ring
  one_mem' := by
    refine ⟨1, 0, I.zero_mem, ?_⟩
    ext <;> simp
  add_mem' := by
    intro p q hp hq
    obtain ⟨r, i, hi, rfl⟩ := hp
    obtain ⟨s, j, hj, rfl⟩ := hq
    refine ⟨r + s, i + j, add_mem hi hj, ?_⟩
    ext <;> simp <;> ring
  zero_mem' := by
    refine ⟨0, 0, I.zero_mem, ?_⟩
    ext <;> simp
  neg_mem' := by
    intro p hp
    obtain ⟨r, i, hi, rfl⟩ := hp
    refine ⟨-r, -i, neg_mem hi, ?_⟩
    ext <;> simp <;> ring

def incAJ (R : Type*) [CommRing R] (I : Ideal R) :
    ↥(AJsub R I) →+* R × R :=
  (AJsub R I).subtype

def diagAJ (R : Type*) [CommRing R] (I : Ideal R) :
    R →+* ↥(AJsub R I) :=
  RingHom.codRestrict (RingHom.prod (RingHom.id R) (RingHom.id R)) (AJsub R I)
    (by
      intro r
      refine ⟨r, 0, I.zero_mem, ?_⟩
      simp)

def specMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    PrimeSpectrum B → PrimeSpectrum A :=
  fun p => ⟨Ideal.comap f p.asIdeal, inferInstance⟩

def O1Z (R : Type*) [CommRing R] (I : Ideal R) : Ideal (R × R) :=
  Ideal.comap (RingHom.snd R R) I

def O2Z (R : Type*) [CommRing R] (I : Ideal R) : Ideal (R × R) :=
  Ideal.comap (RingHom.fst R R) I

def O1Y (R : Type*) [CommRing R] (I : Ideal R) : Ideal ↥(AJsub R I) :=
  Ideal.comap (incAJ R I) (O1Z R I)

def O2Y (R : Type*) [CommRing R] (I : Ideal R) : Ideal ↥(AJsub R I) :=
  Ideal.comap (incAJ R I) (O2Z R I)

def Pbar1 (R : Type*) [CommRing R] (P : Ideal R) : Ideal (R × R) :=
  Ideal.comap (RingHom.fst R R) P

def Pbar2 (R : Type*) [CommRing R] (P : Ideal R) : Ideal (R × R) :=
  Ideal.comap (RingHom.snd R R) P

def P1 (R : Type*) [CommRing R] (I : Ideal R) (P : Ideal R) :
    Ideal ↥(AJsub R I) :=
  Ideal.comap (incAJ R I) (Pbar1 R P)

def P2 (R : Type*) [CommRing R] (I : Ideal R) (P : Ideal R) :
    Ideal ↥(AJsub R I) :=
  Ideal.comap (incAJ R I) (Pbar2 R P)

instance (R : Type*) [CommRing R] (I : Ideal R) (P : Ideal R) [P.IsPrime] :
    (P1 R I P).IsPrime := by
  unfold P1 Pbar1
  infer_instance

instance (R : Type*) [CommRing R] (I : Ideal R) (P : Ideal R) [P.IsPrime] :
    (P2 R I P).IsPrime := by
  unfold P2 Pbar2
  infer_instance

instance (R : Type*) [CommRing R] (P : Ideal R) [P.IsPrime] :
    (Pbar1 R P).IsPrime := by
  unfold Pbar1
  infer_instance

instance (R : Type*) [CommRing R] (P : Ideal R) [P.IsPrime] :
    (Pbar2 R P).IsPrime := by
  unfold Pbar2
  infer_instance

def Vset {A : Type*} [CommRing A] (J : Ideal A) : Set (PrimeSpectrum A) :=
  {p | J ≤ p.asIdeal}

def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] (I : Ideal R), I ≠ ⊤ → I ≠ ⊥ →
    Function.Surjective (specMap (incAJ R I)) ∧
    Function.Surjective (specMap (diagAJ R I)) ∧
    Nonempty ({z : PrimeSpectrum (R × R) // z ∉ Vset (O1Z R I)} ≃ₜ
      {y : PrimeSpectrum ↥(AJsub R I) // y ∉ Vset (O1Y R I)}) ∧
    Nonempty ({z : PrimeSpectrum (R × R) // z ∉ Vset (O2Z R I)} ≃ₜ
      {y : PrimeSpectrum ↥(AJsub R I) // y ∉ Vset (O2Y R I)}) ∧
    Nonempty ({z : PrimeSpectrum (R × R) // z ∉ Vset (O1Z R I)} ≃ₜ
      {x : PrimeSpectrum R // x ∉ Vset I}) ∧
    Nonempty ({z : PrimeSpectrum (R × R) // z ∉ Vset (O2Z R I)} ≃ₜ
      {x : PrimeSpectrum R // x ∉ Vset I}) ∧
    (∀ (P : Ideal R) [P.IsPrime], ¬ I ≤ P →
      P1 R I P = Ideal.comap (incAJ R I) (Pbar1 R P) ∧
      P2 R I P = Ideal.comap (incAJ R I) (Pbar2 R P) ∧
      Nonempty (Localization.AtPrime P ≃+* Localization.AtPrime (P1 R I P)) ∧
      Nonempty (Localization.AtPrime (P1 R I P) ≃+*
        Localization.AtPrime (Pbar1 R P)) ∧
      Nonempty (Localization.AtPrime P ≃+* Localization.AtPrime (P2 R I P)) ∧
      Nonempty (Localization.AtPrime (P2 R I P) ≃+*
        Localization.AtPrime (Pbar2 R P))) ∧
    Nonempty ({y : PrimeSpectrum ↥(AJsub R I) //
        y ∈ Vset (O1Y R I) ∧ y ∈ Vset (O2Y R I)} ≃ₜ
      {x : PrimeSpectrum R // x ∈ Vset I}) ∧
    (∀ (P : Ideal R) [P.IsPrime], I ≤ P →
      Nonempty (Localization.AtPrime (P1 R I P) ≃+*
        ↥(AJsub (Localization.AtPrime P)
          (Ideal.map (algebraMap R (Localization.AtPrime P)) I))))

end Audit.A3549s15
