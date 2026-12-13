import Mathlib

set_option autoImplicit false

namespace Audit.A3109s15

noncomputable def exp_r (r x : ℝ) : ℝ :=
  if r = 0 then Real.exp x else Real.rpow (1 + r * x) (1 / r)

def Operator := ℝ → ℝ

def opLe (A B : Operator) : Prop := ∀ x : ℝ, A x ≤ B x

def opStrictlyPositive (A : Operator) : Prop := ∀ x : ℝ, 0 < A x

noncomputable def opGeometricMean (v : ℝ) (A B : Operator) : Operator :=
  fun x => Real.rpow (A x) (1 - v) * Real.rpow (B x) v

def opArithmeticMean (v : ℝ) (A B : Operator) : Operator :=
  fun x => (1 - v) * A x + v * B x

noncomputable def claim_1 : Prop :=
  ∀ (v r1 r2 m mPrime MPrime M : ℝ)
    (A B : Operator),
    0 ≤ v ∧ v ≤ 1 ∧
    -1 ≤ r1 ∧ r1 < 0 ∧
    0 < r2 ∧ r2 ≤ 1 ∧
    opStrictlyPositive A ∧
    opStrictlyPositive B ∧
    ((0 < m ∧ opLe (fun _ => m) A ∧ opLe A (fun _ => mPrime) ∧
      mPrime < MPrime ∧ opLe (fun _ => MPrime) B ∧ opLe B (fun _ => M)) ∨
     (0 < m ∧ opLe (fun _ => m) B ∧ opLe B (fun _ => mPrime) ∧
      mPrime < MPrime ∧ opLe (fun _ => MPrime) A ∧ opLe A (fun _ => M))) →
    (∀ x : ℝ,
      exp_r r1 ((v * (1 - v) / 2) * ((M / m - 1) / (M / m)) ^ 2) *
          opGeometricMean v A B x ≤
        opArithmeticMean v A B x ∧
      opArithmeticMean v A B x ≤
        exp_r r2 ((v * (1 - v) / 2) * (MPrime / mPrime - 1) ^ 2) *
          opGeometricMean v A B x)

end Audit.A3109s15
