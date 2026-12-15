import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s20

noncomputable def rankDistr (F : Type) [Field F] [Fintype F] (k m : ℕ)
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (i : ℕ) : ℕ :=
  Nat.card { M : Matrix (Fin k) (Fin m) F // M ∈ C ∧ Matrix.rank M = i }

def isMinRank (F : Type) [Field F] [Fintype F] (k m : ℕ)
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (d : ℕ) : Prop :=
  C ≠ ⊥ ∧ 0 < d ∧ (∃ M : Matrix (Fin k) (Fin m) F, M ∈ C ∧ Matrix.rank M = d) ∧
    ∀ M : Matrix (Fin k) (Fin m) F, M ∈ C → 0 < Matrix.rank M → d ≤ Matrix.rank M

def isMRD (F : Type) [Field F] [Fintype F] (k m d : ℕ)
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  (Module.finrank F C : ℤ) = ((max k m : ℕ) : ℤ) * (((min k m : ℕ) : ℤ) - (d : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    (∃ p n : ℕ, p.Prime ∧ 0 < n ∧ p ^ n = Fintype.card F) →
    ∀ k m : ℕ, 0 < k → 0 < m →
    ∀ C : Submodule F (Matrix (Fin k) (Fin m) F), ∀ d : ℕ,
      isMinRank F k m C d → isMRD F k m d C →
      ∀ ℓ : ℕ, d + ℓ ≤ min k m → 0 < rankDistr F k m C (d + ℓ)

end Audit.A2823s20
