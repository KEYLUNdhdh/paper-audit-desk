import Mathlib

set_option autoImplicit false

namespace Audit.A3306s85

def WleF : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 0
  | f + 1, _, 0 => 1
  | f + 1, m, N + 1 => if (N + 1) % 3 ≠ 0 then 0 else -∑ k ∈ Finset.range ((N + 1) / 3), (if ((N + 1) / 3) - m ≤ k then (Nat.choose (N + 1) (3 * k) : ℚ) * WleF f m (3 * k) else 0)
def WgeF : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 0
  | f + 1, _, 0 => 1
  | f + 1, m, N + 1 => if (N + 1) % 3 ≠ 0 then 0 else if (N + 1) / 3 < m then 0 else -∑ k ∈ Finset.range ((N + 1) / 3 - m + 1), (Nat.choose (N + 1) (3 * k) : ℚ) * WgeF f m (3 * k)
def Wle (m n : ℕ) : ℚ := WleF (n + 1) m n
def Wge (m n : ℕ) : ℚ := WgeF (n + 1) m n
def denomLe (m i : ℕ) : ℚ := if i = 0 then 1 else if i % 3 = 0 ∧ i / 3 ≤ m then 1 / (Nat.factorial i : ℚ) else 0
def denomGe (m i : ℕ) : ℚ := if i = 0 then 1 else if i % 3 = 0 ∧ m ≤ i / 3 then 1 / (Nat.factorial i : ℚ) else 0
def claim_1 : Prop := ∀ m : ℕ, 1 ≤ m → PowerSeries.mk (fun n => Wle m n / (Nat.factorial n : ℚ)) * PowerSeries.mk (denomLe m) = 1 ∧ PowerSeries.mk (fun n => Wge m n / (Nat.factorial n : ℚ)) * PowerSeries.mk (denomGe m) = 1

end Audit.A3306s85
