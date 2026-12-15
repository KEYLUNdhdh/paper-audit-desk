import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s16

noncomputable def traceProd {F : Type} [Field F] {k m : ℕ} (M N : Matrix (Fin k) (Fin m) F) : F :=
  ∑ i, ∑ j, M i j * N i j
noncomputable def dualSub {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := {N | ∀ M ∈ C, traceProd M N = 0}
  add_mem' := by
    intro x y hx hy M hM
    have h : traceProd M (x + y) = traceProd M x + traceProd M y := by
      simp [traceProd, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h, hx M hM, hy M hM, add_zero]
  zero_mem' := by simp [traceProd]
  smul_mem' := by
    intro c x hx M hM
    have h : traceProd M (c • x) = c * traceProd M x := by
      simp only [traceProd, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h, hx M hM, mul_zero]
noncomputable def minrk {F : Type} [Field F] [DecidableEq F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sInf {r | ∃ M ∈ C, 0 < M.rank ∧ M.rank = r}
noncomputable def isMRD {F : Type} [Field F] [DecidableEq F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  C = ⊥ ∨ (Module.finrank F (Matrix (Fin k) (Fin m) F) : ℤ) =
    (max k m : ℤ) * ((min k m : ℤ) - (minrk C : ℤ) + 1)
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], IsPrimePow (Fintype.card F) →
  ∀ (k m : ℕ), 0 < k → 0 < m →
  ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)), C < ⊤ → C ≠ ⊥ →
    (minrk (dualSub C) : ℤ) ≤ (min k m : ℤ) - (minrk C : ℤ) + 2 ∧
    ((minrk (dualSub C) : ℤ) = (min k m : ℤ) - (minrk C : ℤ) + 2 ↔ isMRD C)

end Audit.A2823s16
