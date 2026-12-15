import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s22

def dualCode {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := {N | ∀ M ∈ C, Matrix.trace (M * N.transpose) = 0}
  add_mem' := by
    intro a b ha hb M hM
    have h1 := ha M hM
    have h2 := hb M hM
    simp [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add, h1, h2]
  zero_mem' := by
    intro M hM
    simp
  smul_mem' := by
    intro c a ha M hM
    have h1 := ha M hM
    simp [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, h1]

noncomputable def maxrk {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sSup {r | ∃ M, M ∈ C ∧ Matrix.rank M = r}

def IsOptimalAnticode {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  Module.finrank F C = max k m * maxrk C

def claim_1 : Prop :=
  ∀ (q : ℕ), (∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ q = p ^ e) →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
    ∀ (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)),
      IsOptimalAnticode C → IsOptimalAnticode (dualCode C)

end Audit.A2823s22
