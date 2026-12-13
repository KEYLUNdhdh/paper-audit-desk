import Mathlib

set_option autoImplicit false

namespace Audit.A2587s2

def one01 : ↥(Set.Icc (0 : ℝ) 1) :=
  ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩

def mul01 (x y : ↥(Set.Icc (0 : ℝ) 1)) : ↥(Set.Icc (0 : ℝ) 1) :=
  ⟨x.1 * y.1, by
    have hx : 0 ≤ x.1 ∧ x.1 ≤ 1 := Set.mem_Icc.mp x.2
    have hy : 0 ≤ y.1 ∧ y.1 ≤ 1 := Set.mem_Icc.mp y.2
    refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
    calc x.1 * y.1 ≤ 1 * 1 := mul_le_mul hx.2 hy.2 hy.1 zero_le_one
    _ = 1 := mul_one 1⟩

def IsTNorm (T : ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1)) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T x (T y z) = T (T x y) z) ∧
  (∀ x y z, y ≤ z → T x y ≤ T x z) ∧
  (∀ x, T x one01 = x)

def IsGenPseudoHomogeneous
    (T F : ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1)) : Prop :=
  ∀ x y lam, T (mul01 lam x) (mul01 lam y) = F lam (T x y)

def claim_1 : Prop :=
  ∀ (T F : ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1)),
    IsTNorm T → IsGenPseudoHomogeneous T F →
    (Continuous (fun p : ↥(Set.Icc (0 : ℝ) 1) × ↥(Set.Icc (0 : ℝ) 1) => T p.1 p.2) ↔
     Continuous (fun p : ↥(Set.Icc (0 : ℝ) 1) × ↥(Set.Icc (0 : ℝ) 1) => F p.1 p.2))

end Audit.A2587s2
