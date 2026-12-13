import Mathlib

set_option autoImplicit false

namespace Audit.A2584s2

def mul01 (a b : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨a.1 * b.1, by
    have h1 : 0 ≤ a.1 * b.1 := mul_nonneg a.2.1 b.2.1
    have h2 : a.1 * b.1 ≤ b.1 := by
      calc a.1 * b.1 ≤ 1 * b.1 := mul_le_mul_of_nonneg_right a.2.2 b.2.1
      _ = b.1 := one_mul b.1
    exact ⟨h1, le_trans h2 b.2.2⟩⟩

def one01 : Set.Icc (0 : ℝ) 1 :=
  ⟨1, ⟨zero_le_one, le_refl 1⟩⟩

def IsTNorm (T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T x (T y z) = T (T x y) z) ∧
  (∀ x y z, y ≤ z → T x y ≤ T x z) ∧
  ∀ x, T x one01 = x

def IsGeneralPseudoHomogeneous (T F : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) : Prop :=
  IsTNorm T ∧ ∀ x y lam, T (mul01 lam x) (mul01 lam y) = F lam (T x y)

def claim_1 : Prop :=
  ∀ T F : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
    IsGeneralPseudoHomogeneous T F →
    (Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => T p.1 p.2) ↔
     Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => F p.1 p.2))

end Audit.A2584s2
