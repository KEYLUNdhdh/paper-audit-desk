import Mathlib

set_option autoImplicit false

namespace Audit.A3306s9

def WF : ℕ → ℕ → ℤ
  | 0, _ => 0
  | f + 1, 0 => 1
  | f + 1, N + 1 => if (N + 1) % 3 ≠ 0 then 0 else -∑ k ∈ Finset.range ((N + 1) / 3), (Nat.choose (N + 1) (3 * k) : ℤ) * WF f (3 * k)
def Wseq (n : ℕ) : ℤ := WF (n + 1) n
def claim_1 : Prop := ∀ k : ℕ, k ≥ 6 → ¬ ∀ N n : ℕ, n ≤ N → Wseq (3 * n) ≡ Wseq (3 * (N - n)) [ZMOD (3 : ℤ) ^ k]

end Audit.A3306s9
