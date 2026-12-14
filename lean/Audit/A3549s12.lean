import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s12

def AmalgDuplication (R : Type) [CommRing R] (I : Ideal R) : Subring (R × R) where
  carrier := {p | ∃ r : R, ∃ i : R, i ∈ I ∧ p = (r, r + i)}
  one_mem' := ⟨1, 0, I.zero_mem, by apply Prod.ext <;> simp⟩
  mul_mem' := by
    rintro p q ⟨r, i, hi, rfl⟩ ⟨s, j, hj, rfl⟩
    refine ⟨r * s, r * j + s * i + i * j, ?_, ?_⟩
    · have h1 : r * j ∈ I := by
        simpa [smul_eq_mul] using I.smul_mem r hj
      have h2 : s * i ∈ I := by
        simpa [smul_eq_mul] using I.smul_mem s hi
      have h3 : i * j ∈ I := by
        simpa [smul_eq_mul] using I.smul_mem i hj
      exact I.add_mem (I.add_mem h1 h2) h3
    · simp only [Prod.mk_mul_mk]
      congr 1
      ring
  zero_mem' := ⟨0, 0, I.zero_mem, by apply Prod.ext <;> simp⟩
  add_mem' := by
    rintro p q ⟨r, i, hi, rfl⟩ ⟨s, j, hj, rfl⟩
    refine ⟨r + s, i + j, I.add_mem hi hj, ?_⟩
    simp only [Prod.mk_add_mk]
    congr 1
    ring
  neg_mem' := by
    rintro p ⟨r, i, hi, rfl⟩
    refine ⟨-r, -i, I.neg_mem hi, ?_⟩
    apply Prod.ext <;> simp <;> ring

abbrev TotQuot (R : Type) [CommRing R] : Type := Localization (nonZeroDivisors R)

def CompleteIntegralOver {B : Type} [CommRing B] (S : Subring B) (x : B) : Prop :=
  ∃ d : B, d ∈ S ∧ (∀ y : B, d * y = 0 → y = 0) ∧ ∀ n : ℕ, ∃ s : B, s ∈ S ∧ d * x ^ n = s

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊤ → I ≠ ⊥ →
    let A : Subring (R × R) := AmalgDuplication R I
    let TA : Subring (TotQuot R × TotQuot R) :=
      Subring.map (RingHom.prodMap (algebraMap R (TotQuot R))
        (algebraMap R (TotQuot R))) A
    let TRR : Subring (TotQuot R × TotQuot R) :=
      Subring.map (RingHom.prodMap (algebraMap R (TotQuot R))
        (algebraMap R (TotQuot R))) ⊤
    let Rdiag : Subring (TotQuot R × TotQuot R) :=
      RingHom.range (RingHom.prod (algebraMap R (TotQuot R))
        (algebraMap R (TotQuot R)))
    let Rrange : Subring (TotQuot R) :=
      RingHom.range (algebraMap R (TotQuot R))
    (ringKrullDim ↥A = ringKrullDim R) ∧
    (IsNoetherianRing R ↔ IsNoetherianRing ↥A) ∧
    ((∀ x : TotQuot R × TotQuot R,
      IsIntegral ↥Rdiag x ↔
        (x.1 ∈ integralClosure R (TotQuot R) ∧
          x.2 ∈ integralClosure R (TotQuot R))) ∧
     (∀ x : TotQuot R × TotQuot R,
      IsIntegral ↥TA x ↔
        (x.1 ∈ integralClosure R (TotQuot R) ∧
          x.2 ∈ integralClosure R (TotQuot R)))) ∧
    ((∃ r : R, r ∈ I ∧ r ∈ nonZeroDivisors R) →
      (Nonempty (TotQuot ↥A ≃+* (TotQuot R × TotQuot R)) ∧
       (∀ x : TotQuot R × TotQuot R,
        CompleteIntegralOver TA x ↔
          (CompleteIntegralOver Rrange x.1 ∧ CompleteIntegralOver Rrange x.2)) ∧
       (∀ x : TotQuot R × TotQuot R,
        CompleteIntegralOver TRR x ↔
          (CompleteIntegralOver Rrange x.1 ∧ CompleteIntegralOver Rrange x.2))))

end Audit.A3549s12
