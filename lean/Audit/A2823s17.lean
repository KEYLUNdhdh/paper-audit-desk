import Mathlib

set_option autoImplicit false

namespace Audit.A2823s17

noncomputable def minrk {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sInf {i : ℕ | ∃ M ∈ C, M ≠ 0 ∧ Matrix.rank M = i}

def IsMRD {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  Module.finrank F C = max k m * (min k m - minrk C + 1)

noncomputable def rankDist {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (i : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin k) (Fin m) F // M ∈ C ∧ Matrix.rank M = i}

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (p q n k m : ℕ),
    Nat.Prime p → 0 < n → q = p ^ n → Fintype.card F = q →
    0 < k → 0 < m →
    ∀ (C D : Submodule F (Matrix (Fin k) (Fin m) F)),
      C ≠ ⊥ → D ≠ ⊥ → IsMRD C → IsMRD D → minrk C = minrk D →
      ∀ i : ℕ, rankDist C i = rankDist D i

end Audit.A2823s17
