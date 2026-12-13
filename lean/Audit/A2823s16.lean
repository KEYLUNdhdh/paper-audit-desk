import Mathlib

set_option autoImplicit false

namespace Audit.A2823s16

noncomputable def minrk {F : Type*} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sInf {n | ∃ M ∈ C, 0 < M.rank ∧ M.rank = n}

def dualCode {F : Type*} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := {N | ∀ M ∈ C, (M * N.transpose).trace = 0}
  add_mem' := by
    intro N P hN hP M hM
    have h1 := hN M hM
    have h2 := hP M hM
    simp [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add, h1, h2]
  zero_mem' := by
    intro M hM
    simp
  smul_mem' := by
    intro a N hN M hM
    have h1 := hN M hM
    simp [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, h1]

def isMRD {F : Type*} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  C = ⊥ ∨ Module.finrank F C = max k m * (min k m - minrk C + 1)

def claim_1 : Prop :=
  ∀ (q p e k m : ℕ) (F : Type) [Field F] [Fintype F],
    p.Prime → 0 < e → q = p ^ e → Fintype.card F = q → 0 < k → 0 < m →
    ∀ C : Submodule F (Matrix (Fin k) (Fin m) F),
      C < ⊤ → C ≠ ⊥ →
      minrk (dualCode C) ≤ min k m - minrk C + 2 ∧
      (minrk (dualCode C) = min k m - minrk C + 2 ↔ isMRD C)

end Audit.A2823s16
