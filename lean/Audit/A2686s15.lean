import Mathlib

set_option autoImplicit false

namespace Audit.A2686s15

def claim_1 : Prop :=
  ∀ q : ℕ, (∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ q = p ^ k) → 2 ^ 40 ≤ q →
    let Rr : ℝ := 2 ^ 24 * (q : ℝ) ^ 2
    let rr : ℝ := 1024 * (q : ℝ) * Real.log (q : ℝ)
    let aa : ℝ := 1 / (256 * (q : ℝ))
    let nn : ℝ := (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - (q : ℝ) + 1)
    Real.exp (-aa * rr) * nn = Real.exp (-4 * Real.log (q : ℝ)) * nn ∧
    Real.exp (-4 * Real.log (q : ℝ)) * nn ≤ ((q : ℝ) ^ 4)⁻¹ * nn ∧
    ((q : ℝ) ^ 4)⁻¹ * nn ≤ Rr

end Audit.A2686s15
