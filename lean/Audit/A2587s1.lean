import Mathlib

set_option autoImplicit false

namespace Audit.A2587s1

def In01 (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

def IsTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, In01 x → In01 y → In01 (T x y)) ∧
  (∀ x y : ℝ, In01 x → In01 y → T x y = T y x) ∧
  (∀ x y z : ℝ, In01 x → In01 y → In01 z → T x (T y z) = T (T x y) z) ∧
  (∀ x y z : ℝ, In01 x → In01 y → In01 z → y ≤ z → T x y ≤ T x z) ∧
  (∀ x : ℝ, In01 x → T x 1 = x)

def IsFn01 (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, In01 x → In01 y → In01 (F x y)

def IsGenPseudo (T F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y lam : ℝ, In01 x → In01 y → In01 lam → T (lam * x) (lam * y) = F lam (T x y)

def claim_1 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, IsTNorm T → IsFn01 F →
    (IsGenPseudo T F ↔
      ((∀ x y : ℝ, In01 x → In01 y → T x y = min x y) ∧
        (∀ x y : ℝ, In01 x → In01 y → F x y = x * y)) ∨
      (∃ β : ℝ, 0 < β ∧
        (∀ x y : ℝ, In01 x → In01 y → T x y =
          if (0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1) then (max (x ^ β + y ^ β - 1) 0) ^ (1 / β) else 0) ∧
        (∀ x y : ℝ, In01 x → In01 y → F x y =
          if (0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1) then (max (x ^ β + (x * y) ^ β - 1) 0) ^ (1 / β) else 0)) ∨
      ((∀ x y : ℝ, In01 x → In01 y → T x y = x * y) ∧
        (∀ x y : ℝ, In01 x → In01 y → F x y = x ^ 2 * y)) ∨
      (∃ β : ℝ, β < 0 ∧
        (∀ x y : ℝ, In01 x → In01 y → T x y =
          if (0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1) then (x ^ β + y ^ β - 1) ^ (1 / β) else 0) ∧
        (∀ x y : ℝ, In01 x → In01 y → F x y =
          if (0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1) then (x ^ β + (x * y) ^ β - 1) ^ (1 / β) else 0)) ∨
      (∃ c : ℝ, 0 < c ∧ c < 1 ∧
        (∀ x y : ℝ, In01 x → In01 y → T x y =
          if ((0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1) ∧ ¬ (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) then 0 else min x y) ∧
        (∀ x y : ℝ, In01 x → In01 y → F x y =
          if ((0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1) ∧ ¬ (c ≤ x ∧ x < 1 ∧ c ≤ x * y ∧ x * y < 1)) then 0 else x * y)) ∨
      ((∀ x y : ℝ, In01 x → In01 y → T x y =
          if (0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1) then 0 else min x y) ∧
        (∀ x y : ℝ, In01 x → In01 y → F x y =
          if (0 ≤ x ∧ x < 1) then 0 else y)))

end Audit.A2587s1
