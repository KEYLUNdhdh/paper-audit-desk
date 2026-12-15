import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s42

def stepVal (l : List ℤ) : ℤ :=
  - ∑ k ∈ Finset.range l.length, (Nat.choose (3 * l.length) (3 * k) : ℤ) * ((l[k]?).getD 0)

def buildSeq : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => let l := buildSeq n; l ++ [stepVal l]

def lehmerEulerAbs3 (n : ℕ) : ℤ :=
  ((buildSeq n)[n]?).getD 0

def lehmerEuler (n : ℕ) : ℤ :=
  if 3 ∣ n then (-1 : ℤ) ^ (n / 3) * lehmerEulerAbs3 (n / 3) else 0

def calW (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * lehmerEuler n

def claim_1 : Prop :=
  calW (3 * 0) = 1 ∧
  calW (3 * 1) = 1 ∧
  calW (3 * 2) = 19 ∧
  calW (3 * 3) = 1513 ∧
  calW (3 * 4) = 315523 ∧
  calW (3 * 5) = 136085041 ∧
  calW (3 * 6) = 105261234643 ∧
  calW (3 * 7) = 132705221399353 ∧
  calW (3 * 8) = 254604707462013571 ∧
  calW (3 * 9) = 705927677520644167681 ∧
  calW (3 * 10) = 2716778010767155313771539

end Audit.A3306s42
