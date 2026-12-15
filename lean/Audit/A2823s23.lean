import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s23

def traceProd {F : Type*} [Field F] {k m : ℕ}
    (M N : Matrix (Fin k) (Fin m) F) : F :=
  Matrix.trace (M * N.transpose)

def dualSet {F : Type*} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Set (Matrix (Fin k) (Fin m) F) :=
  {N | ∀ M ∈ C, traceProd M N = 0}

noncomputable def maxrk {F : Type*} [Field F] {k m : ℕ}
    (S : Set (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sSup {r : ℕ | ∃ M ∈ S, Matrix.rank M = r}

noncomputable def IsOptimalAnticode {F : Type*} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  Module.finrank F C = max k m * maxrk (C : Set (Matrix (Fin k) (Fin m) F))

noncomputable def claim_1 : Prop :=
  ∀ (q k m : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ q = p ^ e) →
    Nat.card F = q →
    0 < k →
    0 < m →
    ∀ C : Submodule F (Matrix (Fin k) (Fin m) F),
      (maxrk (C : Set (Matrix (Fin k) (Fin m) F)) : ℤ) ≥
        (min k m : ℤ) - (maxrk (dualSet C) : ℤ) ∧
      (((maxrk (C : Set (Matrix (Fin k) (Fin m) F)) : ℤ) =
        (min k m : ℤ) - (maxrk (dualSet C) : ℤ)) ↔
        IsOptimalAnticode C)

end Audit.A2823s23
