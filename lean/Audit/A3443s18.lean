import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s18

structure Code where
  length : Nat
  dimension : Nat
  minDistance : ℝ
  weightEnumerator : ℝ → ℝ

def claim_1 : Prop :=
  ∀ (p s m q r N : Nat),
    p.Prime →
    0 < s →
    0 < m →
    q = p ^ s →
    r = q ^ m →
    0 < N →
    N ∣ (r - 1) →
    Nat.gcd ((r - 1) / (q - 1)) N = 2 →
    ∃ C : Code,
      C.length = (q ^ m - 1) / N ∧
      C.dimension = m ∧
      C.minDistance = ((q - 1 : ℝ) * ((r : ℝ) - Real.sqrt r)) / ((N : ℝ) * (q : ℝ)) ∧
      C.weightEnumerator =
        (fun x =>
          1 +
          ((r : ℝ) - 1) / 2 *
            x ^ (((q - 1 : ℝ) * ((r : ℝ) - Real.sqrt r)) / ((q : ℝ) * (N : ℝ))) +
          ((r : ℝ) - 1) / 2 *
            x ^ (((q - 1 : ℝ) * ((r : ℝ) + Real.sqrt r)) / ((q : ℝ) * (N : ℝ))))

end Audit.A3443s18
