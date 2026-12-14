import Mathlib

set_option autoImplicit false

namespace Audit.A3306s2

def W3fuel : ℕ → ℕ → ℤ
| 0, _ => 0
| _ + 1, 0 => 1
| fuel + 1, n + 1 => - ∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * (n + 1)) (3 * k) : ℕ) : ℤ) * W3fuel fuel k
def W3 : ℕ → ℤ := fun n => W3fuel (n + 1) n
def Wseq : ℕ → ℤ := fun n => if 3 ∣ n then W3 (n / 3) else 0
def claim_1 : Prop := ∀ n m k : ℕ, (3 * n ≡ 3 * m [MOD 2 * 3 ^ k]) → (Wseq (3 * n) ≡ Wseq (3 * m) [ZMOD (3 : ℤ) ^ (k + 1)])

end Audit.A3306s2
