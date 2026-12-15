import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s17

def minRankEq {K : Type} [Field K] [Fintype K] {k m : ℕ}
    (C : Submodule K (Matrix (Fin k) (Fin m) K)) (d : ℕ) : Prop :=
  0 < d ∧ (∃ M : Matrix (Fin k) (Fin m) K, M ∈ C ∧ M.rank = d) ∧
    ∀ M : Matrix (Fin k) (Fin m) K, M ∈ C → M.rank ≠ 0 → d ≤ M.rank

def isMRD {K : Type} [Field K] [Fintype K] {k m : ℕ}
    (C : Submodule K (Matrix (Fin k) (Fin m) K)) (d : ℕ) : Prop :=
  (Module.finrank K C : ℤ) =
    (max k m : ℤ) * ((min k m : ℤ) - (d : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C D : Submodule K (Matrix (Fin k) (Fin m) K)) (d : ℕ),
      C ≠ ⊥ → D ≠ ⊥ → minRankEq C d → minRankEq D d →
      isMRD C d → isMRD D d →
      ∀ i : ℕ,
        Nat.card {M : Matrix (Fin k) (Fin m) K // M ∈ C ∧ M.rank = i} =
          Nat.card {M : Matrix (Fin k) (Fin m) K // M ∈ D ∧ M.rank = i}

end Audit.A2823s17
