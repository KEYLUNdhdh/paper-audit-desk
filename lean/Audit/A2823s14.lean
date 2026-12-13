import Mathlib

set_option autoImplicit false

namespace Audit.A2823s14

def traceProd {F : Type*} [Field F] {k m : ℕ} (M N : Matrix (Fin k) (Fin m) F) : F :=
  (M * N.transpose).trace

def dualCode {F : Type*} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := { N | ∀ M ∈ C, traceProd M N = 0 }
  add_mem' := by
    intro a b ha hb M hM
    have hadd : traceProd M (a + b) = traceProd M a + traceProd M b := by
      simp [traceProd, Matrix.mul_add, Matrix.trace_add]
    rw [hadd, ha M hM, hb M hM, add_zero]
  zero_mem' := by
    intro M hM
    simp [traceProd]
  smul_mem' := by
    intro c a ha M hM
    have hsmul : traceProd M (c • a) = c * traceProd M a := by
      simp [traceProd, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hsmul, ha M hM, mul_zero]

noncomputable def rankDist {F : Type*} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ → ℕ :=
  fun i => Nat.card { M // M ∈ C ∧ M.rank = i }

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F],
    (∃ p n : ℕ, Nat.Prime p ∧ 0 < n ∧ Fintype.card F = p ^ n) →
    ∀ k m : ℕ, 0 < k → 0 < m →
    ∀ C D : Submodule F (Matrix (Fin k) (Fin m) F),
      rankDist C = rankDist D →
      rankDist (dualCode C) = rankDist (dualCode D)

end Audit.A2823s14
