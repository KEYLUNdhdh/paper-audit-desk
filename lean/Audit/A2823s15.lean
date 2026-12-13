import Mathlib

set_option autoImplicit false

namespace Audit.A2823s15

def traceProd {k m : ℕ} {F : Type} [Field F] (M N : Matrix (Fin k) (Fin m) F) : F :=
  (M * N.transpose).trace

def dualSet {k m : ℕ} {F : Type} [Field F] (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Set (Matrix (Fin k) (Fin m) F) :=
  {N | ∀ M ∈ C, traceProd M N = 0}

noncomputable def IsMRDSet {k m : ℕ} {F : Type} [Field F]
    (S : Set (Matrix (Fin k) (Fin m) F)) : Prop :=
  (∀ M ∈ S, M = 0) ∨
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ min k m ∧
      (∀ M ∈ S, M ≠ 0 → d ≤ Matrix.rank M) ∧
      (∃ M ∈ S, Matrix.rank M = d) ∧
      Module.finrank F (Submodule.span F S) = max k m * (min k m + 1 - d)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m q : ℕ),
    0 < k → 0 < m → IsPrimePow q → Nat.card F = q →
    ∀ C : Submodule F (Matrix (Fin k) (Fin m) F),
      IsMRDSet (S := (C : Set (Matrix (Fin k) (Fin m) F))) →
      IsMRDSet (dualSet C)

end Audit.A2823s15
