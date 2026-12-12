import Mathlib

set_option autoImplicit false

namespace Audit.A2584s5

def claim_1 : Prop :=
  ∀ T : ℝ → ℝ → ℝ,
    (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ T x y ∧ T x y ≤ 1) →
    (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → T x y = T y x) →
    (∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 → T x (T y z) = T (T x y) z) →
    (∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 → y ≤ z → T x y ≤ T x z) →
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → T x 1 = x) →
    (∃ F : ℝ → ℝ → ℝ,
      (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ F x y ∧ F x y ≤ 1) ∧
      (∀ x y l : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ l → l ≤ 1 →
        T (l * x) (l * y) = F l (T x y))) →
    ((∀ x0 : ℝ, 0 < x0 → x0 < 1 →
      ContinuousWithinAt (fun x => T x x) (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x0) x0) ↔
    ContinuousOn (fun x => T x x) (Set.Ioo (0 : ℝ) 1))

end Audit.A2584s5
