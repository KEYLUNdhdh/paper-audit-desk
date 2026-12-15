import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s31

def WF : ℕ → ℕ → ℤ
  | 0, _ => 0
  | f + 1, 0 => 1
  | f + 1, N + 1 => if (N + 1) % 3 ≠ 0 then 0 else -∑ k ∈ Finset.range ((N + 1) / 3), (Nat.choose (N + 1) (3 * k) : ℤ) * WF f (3 * k)
def Wseq (n : ℕ) : ℤ := WF (n + 1) n
def claim_1 : Prop := ∀ n : ℕ, n > 0 → Wseq (3 * n) ≡ (-1 : ℤ) ^ n - ∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n) (3 * k) : ℤ) * (-1 : ℤ) ^ k [ZMOD 9] ∧ Wseq (3 * n) ≡ (-1 : ℤ) ^ n [ZMOD 9]

end Audit.A3306s31
