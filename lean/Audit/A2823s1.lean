import Mathlib

set_option autoImplicit false

namespace Audit.A2823s1

def traceProd {F : Type} [Field F] {k m : ℕ} (M N : Matrix (Fin k) (Fin m) F) : F :=
  ∑ i, ∑ j, M i j * N i j

def dualCode {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := {N | ∀ M ∈ C, traceProd M N = 0}
  add_mem' := by
    intro a b ha hb M hM
    have ha0 := ha M hM
    have hb0 := hb M hM
    have h : traceProd M (a + b) = traceProd M a + traceProd M b := by
      simp only [traceProd, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h, ha0, hb0, add_zero]
  zero_mem' := by
    intro M hM
    simp [traceProd]
  smul_mem' := by
    intro c a ha M hM
    have ha0 := ha M hM
    have h : traceProd M (c • a) = c * traceProd M a := by
      simp only [traceProd, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h, ha0, mul_zero]

def claim_1 : Prop :=
  ∀ (q : ℕ) (F : Type) [Field F] [Fintype F], IsPrimePow q → Fintype.card F = q →
    ∀ (k m : ℕ), 0 < k → 0 < m →
    ∀ (C D : Submodule F (Matrix (Fin k) (Fin m) F)),
      dualCode (dualCode C) = C ∧
      Module.finrank F ↥(dualCode C) = k * m - Module.finrank F ↥C ∧
      dualCode (C ⊓ D) = dualCode C ⊔ dualCode D ∧
      dualCode (C ⊔ D) = dualCode C ⊓ dualCode D

end Audit.A2823s1
