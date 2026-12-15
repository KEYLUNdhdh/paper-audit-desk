import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s9

def traceProd {k m : ℕ} {F : Type} [Field F]
    (M N : Matrix (Fin k) (Fin m) F) : F :=
  Matrix.trace (M * N.transpose)

def dualCode {k m : ℕ} {F : Type} [Field F]
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Set (Matrix (Fin k) (Fin m) F) :=
  {N | ∀ M ∈ C, traceProd M N = 0}

def dualSubspace {k : ℕ} {F : Type} [Field F]
    (U : Submodule F (Fin k → F)) : Set (Fin k → F) :=
  {x | ∀ u ∈ U, ∑ i, u i * x i = 0}

def matUSet {k m : ℕ} {F : Type} [Field F]
    (U : Set (Fin k → F)) : Set (Matrix (Fin k) (Fin m) F) :=
  {M | ∀ j, (fun i => M i j) ∈ U}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q k m p e : ℕ),
    Nat.Prime p → 0 < e → q = p ^ e → Fintype.card F = q →
    0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F))
      (U : Submodule F (Fin k → F)),
      (Nat.card ↥((C : Set (Matrix (Fin k) (Fin m) F)) ∩ matUSet (↑U)) : ℚ) =
        (Nat.card ↥C : ℚ) / (q : ℚ) ^ (m * (k - Module.finrank F ↥U)) *
          (Nat.card ↥(dualCode C ∩ matUSet (dualSubspace U)) : ℚ)

end Audit.A2823s9
