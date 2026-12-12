import Mathlib

set_option autoImplicit false

namespace Audit.A2587s6

def claim_1 : Prop :=
  ∀ (T F : ℝ → ℝ → ℝ) (x0 : ℝ),
    (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ T x y ∧ T x y ≤ 1) →
    (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ F x y ∧ F x y ≤ 1) →
    (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → T x y = T y x) →
    (∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
      T x (T y z) = T (T x y) z) →
    (∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
      y ≤ z → T x y ≤ T x z) →
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → T x 1 = x) →
    (∀ x y lam : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ lam → lam ≤ 1 →
      T (lam * x) (lam * y) = F lam (T x y)) →
    (0 < x0 ∧ x0 < 1) →
    Filter.Tendsto (fun x => T x x)
      (nhdsWithin x0 (Set.Ioi x0 ∩ Set.Icc (0 : ℝ) 1)) (nhds x0) →
    (∀ x : ℝ, x0 < x → x < 1 → T x x = x) ∧
    (∀ x y : ℝ, x0 < x → x ≤ 1 → x0 < y → y ≤ 1 → T x y = min x y) ∧
    ((∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → T x y = min x y) ∨
      (T x0 x0 = x0 ∧ ∃ c : ℝ, 0 < c ∧ c < 1 ∧
        ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
          ((((0 < x ∧ x < 1) ∧ (0 < y ∧ y < 1)) ∧
            ¬ (((c ≤ x ∧ x < 1) ∧ (c ≤ y ∧ y < 1)))) → T x y = 0) ∧
          (¬ (((0 < x ∧ x < 1) ∧ (0 < y ∧ y < 1)) ∧
            ¬ (((c ≤ x ∧ x < 1) ∧ (c ≤ y ∧ y < 1)))) → T x y = min x y)))

end Audit.A2587s6
