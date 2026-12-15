import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s3

def eulerList : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => eulerList n ++ [ - ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * (n + 1)) (2 * k) : ℕ) : ℤ) * (((eulerList n)[k]?).getD 0) ]
def eulerEven (n : ℕ) : ℤ := (((eulerList n)[n]?).getD 0)
def eulerNum (m : ℕ) : ℤ := if m % 2 = 1 then 0 else eulerEven (m / 2)
def claim_1 : Prop := ∀ n m k : ℕ, (eulerNum (2 * n) ≡ eulerNum (2 * m) [ZMOD (2 : ℤ) ^ k]) ↔ (2 * n ≡ 2 * m [MOD 2 ^ k])

end Audit.A3306s3
