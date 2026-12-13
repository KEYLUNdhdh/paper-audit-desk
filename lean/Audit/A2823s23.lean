import Mathlib

set_option autoImplicit false

namespace Audit.A2823s23

noncomputable def dualCode {k m : ℕ} {F : Type*} [Field F]
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := {N | ∀ M ∈ C, Matrix.trace (M * N.transpose) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy M hM
    have hx' := hx M hM
    have hy' := hy M hM
    simp [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add, hx', hy']
  smul_mem' := by
    intro a x hx M hM
    have hx' := hx M hM
    simp [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, hx']

noncomputable def maxrk {k m : ℕ} {F : Type*} [Field F]
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sSup {r | ∃ M ∈ C, Matrix.rank M = r}

noncomputable def optimalAnticode {k m : ℕ} {F : Type*} [Field F]
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  Module.finrank F C = max k m * maxrk C

def claim_1 : Prop :=
  ∀ (q k m : ℕ), IsPrimePow q → 0 < k → 0 < m →
    ∀ (F : Type*) [Field F] [Fintype F], Fintype.card F = q →
      ∀ C : Submodule F (Matrix (Fin k) (Fin m) F),
        ((min k m : ℤ) - (maxrk (dualCode C) : ℤ) ≤ (maxrk C : ℤ)) ∧
        (((maxrk C : ℤ) = (min k m : ℤ) - (maxrk (dualCode C) : ℤ)) ↔
          optimalAnticode C)

end Audit.A2823s23
