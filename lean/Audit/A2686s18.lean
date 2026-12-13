import Mathlib

set_option autoImplicit false

namespace Audit.A2686s18

def claim_1 : Prop :=
  ∀ q : Nat, Nat.Prime q → 2 ^ 40 ≤ q →
    let Q : ℝ := (q : ℝ)
    let r : ℝ := 1024 * Q * Real.log Q
    let t : ℝ := 2 ^ 30 * Q * (Real.log Q) ^ 2
    Q ^ (4 * r) ≤ Real.exp (t / 2) ∧ Real.exp (t / 2) ≤ 2 ^ t

end Audit.A2686s18
