import Mathlib

set_option autoImplicit false

namespace Audit.A2584s1

def In01 (x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1

def IsTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, In01 x → In01 y → In01 (T x y)) ∧
  (∀ x y : ℝ, In01 x → In01 y → T x y = T y x) ∧
  (∀ x y z : ℝ, In01 x → In01 y → In01 z → T x (T y z) = T (T x y) z) ∧
  (∀ x y z : ℝ, In01 x → In01 y → In01 z → y ≤ z → T x y ≤ T x z) ∧
  (∀ x : ℝ, In01 x → T x 1 = x)

def IsBinaryFunction01 (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, In01 x → In01 y → In01 (F x y)

def GeneralPseudoHomogeneous (T F : ℝ → ℝ → ℝ) : Prop :=
  IsTNorm T ∧ IsBinaryFunction01 F ∧
  (∀ x y u : ℝ, In01 x → In01 y → In01 u → T (u * x) (u * y) = F u (T x y))

def Case1 (T F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, In01 x → In01 y → T x y = min x y) ∧
  (∀ x y : ℝ, In01 x → In01 y → F x y = x * y)

def Case2 (T F : ℝ → ℝ → ℝ) : Prop :=
  ∃ β : ℝ, 0 < β ∧
  (∀ x y : ℝ, In01 x → In01 y →
    ((0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1) → T x y = (max (x ^ β + y ^ β - 1) 0) ^ (1 / β)) ∧
    (¬ (0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1) → T x y = 0)) ∧
  (∀ x y : ℝ, In01 x → In01 y →
    ((0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1) → F x y = (max (x ^ β + (x * y) ^ β - 1) 0) ^ (1 / β)) ∧
    (¬ (0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1) → F x y = 0))

def Case3 (T F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, In01 x → In01 y → T x y = x * y) ∧
  (∀ x y : ℝ, In01 x → In01 y → F x y = x ^ 2 * y)

def Case4 (T F : ℝ → ℝ → ℝ) : Prop :=
  ∃ β : ℝ, β < 0 ∧
  (∀ x y : ℝ, In01 x → In01 y →
    ((0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1) → T x y = (x ^ β + y ^ β - 1) ^ (1 / β)) ∧
    (¬ (0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1) → T x y = 0)) ∧
  (∀ x y : ℝ, In01 x → In01 y →
    ((0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1) → F x y = (x ^ β + (x * y) ^ β - 1) ^ (1 / β)) ∧
    (¬ (0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1) → F x y = 0))

def Case5 (T F : ℝ → ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧
  (∀ x y : ℝ, In01 x → In01 y →
    (((0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1) ∧ ¬ (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) → T x y = 0) ∧
    (¬ ((0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1) ∧ ¬ (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) → T x y = min x y)) ∧
  (∀ x y : ℝ, In01 x → In01 y →
    (((0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1) ∧ ¬ (c ≤ x ∧ x < 1 ∧ c ≤ x * y ∧ x * y < 1)) → F x y = 0) ∧
    (¬ ((0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1) ∧ ¬ (c ≤ x ∧ x < 1 ∧ c ≤ x * y ∧ x * y < 1)) → F x y = x * y))

def Case6 (T F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, In01 x → In01 y →
    ((0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1) → T x y = 0) ∧
    (¬ (0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1) → T x y = min x y)) ∧
  (∀ x y : ℝ, In01 x → In01 y →
    ((0 ≤ x ∧ x < 1) → F x y = 0) ∧
    ((x = 1) → F x y = y))

def claim_1 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, GeneralPseudoHomogeneous T F ↔
    Case1 T F ∨ Case2 T F ∨ Case3 T F ∨ Case4 T F ∨ Case5 T F ∨ Case6 T F

end Audit.A2584s1
