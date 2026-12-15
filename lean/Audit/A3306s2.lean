import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s2

def nextVal (L : List ℤ) (n : ℕ) : ℤ :=
  - ∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * (n + 1)) (3 * k) : ℤ) * (L.getD k 0)

def buildW : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => let L := buildW n; L ++ [nextVal L n]

def W3aux (n : ℕ) : ℤ := (buildW n).getLastD 0

def lehmerW (n : ℕ) : ℤ := if 3 ∣ n then W3aux (n / 3) else 0

def claim_1 : Prop :=
  ∀ n m k : ℕ, 3 * n ≡ 3 * m [MOD 2 * 3 ^ k] →
    lehmerW (3 * n) ≡ lehmerW (3 * m) [ZMOD ((3 ^ (k + 1) : ℕ) : ℤ)]

end Audit.A3306s2
