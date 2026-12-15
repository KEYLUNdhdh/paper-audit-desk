import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s54

def lehmerW3list : ℕ → List ℤ
  | 0 => [1]
  | n + 1 =>
      let prev := lehmerW3list n
      prev ++ [ - ∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * (n + 1)) (3 * k) : ℤ) * (prev[k]?.getD 0) ]

def lehmerW3 (n : ℕ) : ℤ :=
  (lehmerW3list n)[n]?.getD 0

def lehmerW (n : ℕ) : ℚ :=
  if 3 ∣ n then (lehmerW3 (n / 3) : ℚ) else 0

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    lehmerW (3 * n) =
      (Nat.factorial (3 * n) : ℚ) *
        ∑ t ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (n + 1)),
          if ∑ i : Fin n, (i.val + 1) * t i = n then
            (((∑ i : Fin n, t i).factorial : ℚ) / ∏ i : Fin n, (Nat.factorial (t i) : ℚ)) *
              ∏ i : Fin n, (((-1 : ℚ) / (Nat.factorial (3 * (i.val + 1)) : ℚ)) ^ t i)
          else 0

end Audit.A3306s54
