import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s6

noncomputable abbrev TotFrac (R : Type*) [CommRing R] := Localization (nonZeroDivisors R)
def RplusEModule (R : Type*) [CommRing R] (E : Submodule R (TotFrac R)) :
    Submodule R (TotFrac R) where
  carrier := {z | ∃ r : R, ∃ e : TotFrac R, e ∈ E ∧ algebraMap R (TotFrac R) r + e = z}
  add_mem' := by
    rintro _ _ ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    exact ⟨r + s, e + f, E.add_mem he hf, by simp only [map_add]; abel⟩
  zero_mem' := ⟨0, 0, E.zero_mem, by simp⟩
  smul_mem' := by
    intro c z hz
    obtain ⟨r, e, he, rfl⟩ := hz
    exact ⟨c * r, algebraMap R (TotFrac R) c * e,
      by simpa [Algebra.smul_def] using E.smul_mem c he,
      by simp [Algebra.smul_def, map_mul, mul_add]⟩
def RplusE (R : Type*) [CommRing R] (E : Submodule R (TotFrac R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Subring (TotFrac R) where
  carrier := {z | ∃ r : R, ∃ e : TotFrac R, e ∈ E ∧ algebraMap R (TotFrac R) r + e = z}
  mul_mem' := by
    rintro _ _ ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    refine ⟨r * s, algebraMap R (TotFrac R) r * f + algebraMap R (TotFrac R) s * e + e * f, ?_, ?_⟩
    · simpa [Algebra.smul_def] using
        E.add_mem (E.add_mem (E.smul_mem r hf) (E.smul_mem s he)) (hEE e he f hf)
    · simp only [map_mul]; ring
  one_mem' := ⟨1, 0, E.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    exact ⟨r + s, e + f, E.add_mem he hf, by simp only [map_add]; abel⟩
  zero_mem' := ⟨0, 0, E.zero_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨r, e, he, rfl⟩
    exact ⟨-r, -e, E.neg_mem he, by simp [map_neg, neg_add, add_comm]⟩
def AmalDup (R : Type*) [CommRing R] (E : Submodule R (TotFrac R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Subring (R × TotFrac R) where
  carrier := {p | ∃ e : TotFrac R, e ∈ E ∧ algebraMap R (TotFrac R) p.1 + e = p.2}
  mul_mem' := by
    intro p q hp hq
    obtain ⟨e, he, hp⟩ := hp
    obtain ⟨f, hf, hq⟩ := hq
    refine ⟨algebraMap R (TotFrac R) p.1 * f + algebraMap R (TotFrac R) q.1 * e + e * f, ?_, ?_⟩
    · simpa [Algebra.smul_def] using
        E.add_mem (E.add_mem (E.smul_mem p.1 hf) (E.smul_mem q.1 he)) (hEE e he f hf)
    · show algebraMap R (TotFrac R) (p.1 * q.1) +
          (algebraMap R (TotFrac R) p.1 * f + algebraMap R (TotFrac R) q.1 * e + e * f) =
        p.2 * q.2
      rw [← hp, ← hq]; simp only [map_mul]; ring
  one_mem' := ⟨0, E.zero_mem, by simp⟩
  add_mem' := by
    intro p q hp hq
    obtain ⟨e, he, hp⟩ := hp
    obtain ⟨f, hf, hq⟩ := hq
    refine ⟨e + f, E.add_mem he hf, ?_⟩
    show algebraMap R (TotFrac R) (p.1 + q.1) + (e + f) = p.2 + q.2
    rw [← hp, ← hq]; simp only [map_add]; abel
  zero_mem' := ⟨0, E.zero_mem, by simp⟩
  neg_mem' := by
    intro p hp
    obtain ⟨e, he, hp⟩ := hp
    refine ⟨-e, E.neg_mem he, ?_⟩
    show algebraMap R (TotFrac R) (-p.1) + -e = -p.2
    rw [← hp]; simp [map_neg, neg_add, add_comm]
def AmalToProd (R : Type*) [CommRing R] (E : Submodule R (TotFrac R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) :
    (AmalDup R E hEE) →+* (R × (RplusE R E hEE)) :=
  RingHom.prod
    ((RingHom.fst R (TotFrac R)).comp (AmalDup R E hEE).subtype)
    (((RingHom.snd R (TotFrac R)).comp (AmalDup R E hEE).subtype).codRestrict
      (RplusE R E hEE) (fun p => by
        obtain ⟨e, he, hp⟩ := p.2
        exact ⟨p.1.1, e, he, hp⟩))
instance (R : Type*) [CommRing R] (E : Submodule R (TotFrac R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) :
    Algebra (AmalDup R E hEE) (R × (RplusE R E hEE)) :=
  RingHom.toAlgebra (AmalToProd R E hEE)
def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (TotFrac R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E),
    Module.Finite (AmalDup R E hEE) (R × (RplusE R E hEE)) ∧
    (∀ x : R × (RplusE R E hEE), IsIntegral (AmalDup R E hEE) x) ∧
    ringKrullDim (AmalDup R E hEE) = ringKrullDim (R × (RplusE R E hEE)) ∧
    ringKrullDim (R × (RplusE R E hEE)) =
      ringKrullDim R ⊔ ringKrullDim (RplusE R E hEE)

end Audit.A3549s6
