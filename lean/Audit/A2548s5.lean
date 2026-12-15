import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2548s5

def qm (m u : ℕ) : ℕ :=
  if Nat.Coprime m u then ((u ^ Nat.totient m - 1) / m) % m else 0
def eu (p u : ℕ) : ℕ :=
  if (qm (2 * p) u : ℚ) / ((2 * p : ℕ) : ℚ) < 1 / 2 then 0 else 1
def claim_1 : Prop :=
  (∀ m u : ℕ, 1 < m →
    (Nat.Coprime m u → qm m u = ((u ^ Nat.totient m - 1) / m) % m) ∧
    (¬ Nat.Coprime m u → qm m u = 0) ∧
    qm m u < m) ∧
  (∀ p : ℕ, Nat.Prime p → Odd p → ∀ u : ℕ,
    ((0 ≤ (qm (2 * p) u : ℚ) / ((2 * p : ℕ) : ℚ) ∧
      (qm (2 * p) u : ℚ) / ((2 * p : ℕ) : ℚ) < 1 / 2) → eu p u = 0) ∧
    ((1 / 2 ≤ (qm (2 * p) u : ℚ) / ((2 * p : ℕ) : ℚ) ∧
      (qm (2 * p) u : ℚ) / ((2 * p : ℕ) : ℚ) < 1) → eu p u = 1) ∧
    eu p (u + 2 * p ^ 2) = eu p u)

end Audit.A2548s5
