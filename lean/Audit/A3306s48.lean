import Mathlib

set_option autoImplicit false

namespace Audit.A3306s48

def valsW : ℕ → List ℤ
  | 0 => [1]
  | n + 1 =>
      let p := valsW n
      p ++ [ - ∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * (n + 1)) (3 * k) : ℤ) * p.getD k 0 ]
def W3 (n : ℕ) : ℤ := (valsW n).getD n 0
def W (n : ℕ) : ℤ := if 3 ∣ n then W3 (n / 3) else 0
def valsLe (m : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 =>
      let p := valsLe m n
      p ++ [ - ∑ k ∈ Finset.Ico (max ((n + 1) - m) 0) (n + 1), (Nat.choose (3 * (n + 1)) (3 * k) : ℤ) * p.getD k 0 ]
def WleNat (m n : ℕ) : ℤ := if 3 ∣ n then (valsLe m (n / 3)).getD (n / 3) 0 else 0
def valsGe (m : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 =>
      let p := valsGe m n
      p ++ [ if n + 1 < m then 0 else - ∑ k ∈ Finset.range ((n + 1) - m + 1), (Nat.choose (3 * (n + 1)) (3 * k) : ℤ) * p.getD k 0 ]
def Wge (m n : ℕ) : ℤ := if 3 ∣ n then (valsGe m (n / 3)).getD (n / 3) 0 else 0
def Wle (m : WithTop ℕ) (n : ℕ) : ℤ :=
  match m with
  | ⊤ => W n
  | (m : ℕ) => WleNat m n
def claim_1 : Prop :=
  (∀ n : ℕ, W n = Wle ⊤ n) ∧ (∀ n : ℕ, W n = Wge 1 n)

end Audit.A3306s48
