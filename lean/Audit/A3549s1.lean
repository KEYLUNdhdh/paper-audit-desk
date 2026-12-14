import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s1

def rPlusE {R : Type*} [CommRing R] {T : Type*} [CommRing T]
    [Algebra R T] (E : Submodule R T) : Set T :=
  {z : T | ∃ r : R, ∃ e ∈ E, z = algebraMap R T r + e}

def eColonE {R : Type*} [CommRing R] {T : Type*} [CommRing T]
    [Algebra R T] (E : Submodule R T) : Set T :=
  {z : T | ∀ e ∈ E, z * e ∈ E}

def jPlusE {R : Type*} [CommRing R] {T : Type*} [CommRing T]
    [Algebra R T] (E : Submodule R T) (J : Ideal R) : Set T :=
  {z : T | ∃ j ∈ J, ∃ e ∈ E, z = algebraMap R T j + e}

def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] (T : Type*) [CommRing T]
    [Algebra R T] (E : Submodule R T) (J : Ideal R),
    let EE : Prop := ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E
    let RR : Set T := Set.range (algebraMap R T)
    (EE ↔
      ∃ S : Subring T,
        RR ⊆ (S : Set T) ∧ (E : Set T) ⊆ (S : Set T) ∧
        ∀ s ∈ (S : Set T), ∀ e ∈ E, s * e ∈ E) ∧
    (EE →
      rPlusE E ⊆ eColonE E ∧
      ∃ S : Subring T,
        (S : Set T) = rPlusE E ∧ RR ⊆ (S : Set T) ∧
        (E : Set T) ⊆ (S : Set T) ∧
        ∀ s ∈ (S : Set T), ∀ e ∈ E, s * e ∈ E) ∧
    (EE →
      (∀ r : R, algebraMap R T r ∈ rPlusE E) ∧
      (∀ r : R, ∃ x : T,
        x ∈ rPlusE E ∧
        (∃ q : T, (algebraMap R T r - q) = 0 ∧ q ∈ E))) ∧
    (EE →
      (E : Set T) ⊆ jPlusE E J ∧
      ∃ I : Ideal T,
        (I : Set T) = jPlusE E J ∧
        (∀ r : R, algebraMap R T r ∈ I ↔
          ∃ j ∈ J, ∃ e ∈ E,
            algebraMap R T j + e = algebraMap R T r) ∧
        (∀ x ∈ I, ∀ y ∈ I, x - y ∈ I) ∧
        (∀ x ∈ I, ∀ t : T, t * x ∈ I))

end Audit.A3549s1
