import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s73

def tfac : ℕ → ℤ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 1 then 1 else 0
  | n + 2, k => tfac n (k - 2) - (((n : ℚ) ^ 2) / 4) * tfac n k
def tZ : ℤ → ℤ → ℚ := fun n k => if 0 ≤ n then tfac n.toNat k else 0
def claim_1 : Prop := ∀ n k : ℤ, tZ n k = tZ (n - 2) (k - 2) - ((((n : ℚ) - 2) ^ 2) / 4) * tZ (n - 2) k ∧ (0 < n → tZ n 0 = 0) ∧ (0 ≤ n → tZ n n = 1) ∧ ((Odd (n + k) ∨ k > n ∨ k < 0) → tZ n k = 0)

end Audit.A3306s73
