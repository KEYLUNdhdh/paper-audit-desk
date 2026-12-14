import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s11

def RJoinI {R : Type*} [CommRing R] (I : Ideal R) : Subring (R × R) where
  carrier := {p | Prod.snd p - Prod.fst p ∈ I}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.snd_mul, Prod.fst_mul] at ha hb ⊢
    have hh : Prod.snd a * Prod.snd b - Prod.fst a * Prod.fst b =
        Prod.snd a * (Prod.snd b - Prod.fst b) +
          (Prod.snd a - Prod.fst a) * Prod.fst b := by ring
    rw [hh]
    exact I.add_mem (I.mul_mem_left (Prod.snd a) hb) (I.mul_mem_right (Prod.fst b) ha)
  one_mem' := by
    simp only [Set.mem_setOf_eq, Prod.snd_one, Prod.fst_one, sub_self]
    exact I.zero_mem
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.snd_add, Prod.fst_add] at ha hb ⊢
    have hh : (Prod.snd a + Prod.snd b) - (Prod.fst a + Prod.fst b) =
        (Prod.snd a - Prod.fst a) + (Prod.snd b - Prod.fst b) := by ring
    rw [hh]
    exact I.add_mem ha hb
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Prod.snd_zero, Prod.fst_zero, sub_self]
    exact I.zero_mem
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Prod.snd_neg, Prod.fst_neg] at ha ⊢
    have hh : -Prod.snd a - -Prod.fst a = -(Prod.snd a - Prod.fst a) := by ring
    rw [hh]
    exact I.neg_mem ha

def vPrime {R : Type*} [CommRing R] (I : Ideal R) : ↥(RJoinI I) →+* R :=
  (RingHom.fst R R).comp (Subring.subtype (RJoinI I))

def uPrime {R : Type*} [CommRing R] (I : Ideal R) : ↥(RJoinI I) →+* R × R :=
  Subring.subtype (RJoinI I)

def uMap {R : Type*} [CommRing R] (I : Ideal R) : R →+* R × (R ⧸ I) :=
  RingHom.prod (RingHom.id R) (Ideal.Quotient.mk I)

def vMap {R : Type*} [CommRing R] (I : Ideal R) : R × R →+* R × (R ⧸ I) :=
  RingHom.prod (RingHom.fst R R) ((Ideal.Quotient.mk I).comp (RingHom.snd R R))

def claim_1 : Prop :=
  ∀ {R : Type*} [CommRing R] (I : Ideal R), I ≠ ⊤ → I ≠ ⊥ →
    ((uMap I).comp (vPrime I) = (vMap I).comp (uPrime I) ∧
    (∀ {S : Type*} [CommRing S] (f : S →+* R) (g : S →+* R × R),
      (vMap I).comp g = (uMap I).comp f →
      ∃! h : S →+* ↥(RJoinI I), (uPrime I).comp h = g ∧ (vPrime I).comp h = f) ∧
    (∀ x : ↥(RJoinI I), x ∈ RingHom.ker (vPrime I) ↔
      Prod.fst (Subtype.val x) = 0 ∧ Prod.snd (Subtype.val x) ∈ I) ∧
    (∀ x : R × R, x ∈ RingHom.ker (vMap I) ↔
      Prod.fst x = 0 ∧ Prod.snd x ∈ I) ∧
    (∀ x : ↥(RJoinI I),
      x ∈ RingHom.ker (vPrime I) ↔ x ∈ RingHom.ker ((vMap I).comp (uPrime I))) ∧
    (∀ x : ↥(RJoinI I),
      (x ∈ RingHom.ker ((RingHom.snd R R).comp (uPrime I)) ↔
        Prod.fst (Subtype.val x) ∈ I ∧ Prod.snd (Subtype.val x) = 0)) ∧
    Nonempty (↥(RJoinI I) ⧸ RingHom.ker (vPrime I) ≃+* R) ∧
    Nonempty (↥(RJoinI I) ⧸ RingHom.ker ((RingHom.snd R R).comp (uPrime I)) ≃+* R) ∧
    (IsDomain R →
      IsReduced ↥(RJoinI I) ∧
      (RingHom.ker (vPrime I)).IsPrime ∧
      (RingHom.ker ((RingHom.snd R R).comp (uPrime I))).IsPrime ∧
      ∀ P : Ideal ↥(RJoinI I), P.IsPrime → P ≠ ⊤ →
        ((∀ Q : Ideal ↥(RJoinI I), Q.IsPrime → Q ≠ ⊤ → Q ≤ P → Q = P) ↔
          P = RingHom.ker (vPrime I) ∨
          P = RingHom.ker ((RingHom.snd R R).comp (uPrime I)))))

end Audit.A3549s11
