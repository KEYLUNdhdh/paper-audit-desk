import Mathlib

set_option autoImplicit false

namespace Audit.A2823s19

def traceProd {Fq : Type} [Field Fq] {k m : ℕ}
    (M N : Matrix (Fin k) (Fin m) Fq) : Fq :=
  Matrix.trace (M * N.transpose)

def dualCode {Fq : Type} [Field Fq] {k m : ℕ}
    (C : Submodule Fq (Matrix (Fin k) (Fin m) Fq)) :
    Submodule Fq (Matrix (Fin k) (Fin m) Fq) where
  carrier := {N | ∀ M : Matrix (Fin k) (Fin m) Fq, M ∈ C → traceProd M N = 0}
  add_mem' := by
    intro a b ha hb M hM
    have ha1 := ha M hM
    have hb1 := hb M hM
    unfold traceProd at ha1 hb1 ⊢
    rw [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add, ha1, hb1, add_zero]
  zero_mem' := by
    intro M hM
    simp [traceProd]
  smul_mem' := by
    intro c a ha M hM
    have ha1 := ha M hM
    unfold traceProd at ha1 ⊢
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, ha1, smul_zero]

noncomputable def minRank {Fq : Type} [Field Fq] [DecidableEq Fq] {k m : ℕ}
    (C : Submodule Fq (Matrix (Fin k) (Fin m) Fq)) : ℕ :=
  sInf {r : ℕ | ∃ M : Matrix (Fin k) (Fin m) Fq, M ∈ C ∧ 0 < Matrix.rank M ∧ Matrix.rank M = r}

noncomputable def maxRank {Fq : Type} [Field Fq] [DecidableEq Fq] {k m : ℕ}
    (C : Submodule Fq (Matrix (Fin k) (Fin m) Fq)) : ℕ :=
  sSup {r : ℕ | ∃ M : Matrix (Fin k) (Fin m) Fq, M ∈ C ∧ Matrix.rank M = r}

def claim_1 : Prop :=
  ∀ (q : ℕ), (∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ p ^ e = q) →
    ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq],
      Fintype.card Fq = q →
      ∀ k m : ℕ, 0 < k → 0 < m →
        ∀ C : Submodule Fq (Matrix (Fin k) (Fin m) Fq), C ≠ ⊥ →
          minRank C ≤ maxRank (dualCode C) + 1

end Audit.A2823s19
