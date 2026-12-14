import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s7

def eta {K : Type} [Field K] [DecidableEq K] [Fintype K] (x : K) : ℤ := by
  classical
  exact if x = 0 then 0 else if IsSquare x then 1 else -1
def solCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (d : ℕ) (c b : K) : ℕ :=
  Finset.card (Finset.univ.filter fun x => (x + 1) ^ d - c * x ^ d = b)
def omega {K : Type} [Field K] [Fintype K] [DecidableEq K] (d : ℕ) (c : K) (i : ℕ) : ℕ :=
  Finset.card (Finset.univ.filter fun b => solCount d c b = i)
def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p], Nat.Prime p → 1 ≤ n → Fintype.card K = p ^ n → (p % 4 = 1 ∨ (p % 4 = 3 ∧ Even n)) → ∀ c : K, c ^ 2 = -1 → Even n → (p % 8 = 3 ∨ p % 8 = 7) → (p % 4 = 1 ∧ Even n) →
    ((omega ((p ^ n + 1) / 2) c 0 : ℚ) = 1 / 8 * ((p ^ n : ℚ) + 2 * ((-(p : ℤ)) ^ (n / 2) : ℚ) + 5) ∧
    (omega ((p ^ n + 1) / 2) c 1 : ℚ) = 1 / 4 * (3 * (p ^ n : ℚ) - 2 * ((-(p : ℤ)) ^ (n / 2) : ℚ) - 5) ∧
    (omega ((p ^ n + 1) / 2) c 2 : ℚ) = 1 / 8 * ((p ^ n : ℚ) + 2 * ((-(p : ℤ)) ^ (n / 2) : ℚ) + 5))

end Audit.A3774s7
