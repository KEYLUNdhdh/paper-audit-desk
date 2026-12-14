import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3109s15

structure PositiveOperator where
  carrier : Type
  le : carrier → carrier → Prop
  lt : carrier → carrier → Prop
  one : carrier
  smul : ℝ → carrier → carrier
  arithmeticMean : ℝ → carrier → carrier → carrier
  geometricMean : ℝ → carrier → carrier → carrier

def PositiveOperator.const (o : PositiveOperator) (x : ℝ) : o.carrier :=
  o.smul x o.one

noncomputable def expGeneralized (r x : ℝ) : ℝ :=
  if h : 0 ≤ 1 + r * x then
    Real.rpow (1 + r * x) (1 / r)
  else
    0

def claim_1 : Prop :=
  ∀ (o : PositiveOperator) (A B : o.carrier)
    (v r₁ r₂ m m' M' M : ℝ),
    0 ≤ v ∧ v ≤ 1 ∧
    -1 ≤ r₁ ∧ r₁ < 0 ∧
    0 < r₂ ∧ r₂ ≤ 1 ∧
    ((0 < m ∧
        o.le (o.const m) A ∧ o.le A (o.const m') ∧
        o.lt (o.const m') (o.const M') ∧
        o.le (o.const M') B ∧ o.le B (o.const M)) ∨
      (0 < m ∧
        o.le (o.const m) B ∧ o.le B (o.const m') ∧
        o.lt (o.const m') (o.const M') ∧
        o.le (o.const M') A ∧ o.le A (o.const M))) →
      let h := M / m
      let h' := M' / m'
      let x₁ := v * (1 - v) / 2 * ((h - 1) / h) ^ 2
      let x₂ := v * (1 - v) / 2 * (h' - 1) ^ 2
      o.le
        (o.smul (expGeneralized r₁ x₁) (o.geometricMean v A B))
        (o.arithmeticMean v A B) ∧
      o.le
        (o.arithmeticMean v A B)
        (o.smul (expGeneralized r₂ x₂) (o.geometricMean v A B))

end Audit.A3109s15
