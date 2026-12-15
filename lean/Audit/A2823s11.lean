import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s11

def colVec {F : Type} [Field F] {k m : ℕ} (M : Matrix (Fin k) (Fin m) F) (j : Fin m) : Fin k → F :=
  fun i => M i j

def matUSet {F : Type} [Field F] {k m : ℕ} (U : Submodule F (Fin k → F)) : Set (Matrix (Fin k) (Fin m) F) :=
  {M | ∀ j : Fin m, colVec M j ∈ U}

def qbinom (q s t : ℕ) : ℚ :=
  if t > s then 0 else ∏ i ∈ Finset.range t, (((q : ℚ) ^ (s - i) - 1) / ((q : ℚ) ^ (i + 1) - 1))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m s : ℕ),
    (∃ p n : ℕ, p.Prime ∧ 0 < n ∧ Fintype.card F = p ^ n) →
    0 < k →
    0 < m →
    s ≤ k →
    ∀ C : Submodule F (Matrix (Fin k) (Fin m) F),
      (∑ U : Submodule F (Fin k → F),
        if Module.finrank F U = s then
          (Nat.card {M : Matrix (Fin k) (Fin m) F // M ∈ C ∧ M ∈ matUSet U} : ℚ)
        else 0)
      =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.card {x : C // Matrix.rank (x : Matrix (Fin k) (Fin m) F) = i} : ℚ) *
          qbinom (Fintype.card F) (k - i) (k - s)

end Audit.A2823s11
