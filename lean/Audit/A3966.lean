import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3966

open BigOperators

/-- 有理值概率分布：逐点非负且总和为 1。 -/
def isProb {n : ℕ} (P : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ P i) ∧ (∑ i, P i) = 1

/-- 全变差距离（有理值有限形式）。 -/
noncomputable def tvDist (n : ℕ) (P Q : Fin n → ℚ) : ℚ :=
  (2 : ℚ)⁻¹ * ∑ ω, |P ω - Q ω|

/-- 平坦分布：在非空子集 A 上均匀。 -/
noncomputable def flatDist (n : ℕ) (A : Finset (Fin n)) (ω : Fin n) : ℚ :=
  if ω ∈ A then (A.card : ℚ)⁻¹ else 0

/-- 共享随机源 r ~ μ 下，函数在输入 P 处的输出分布。 -/
noncomputable def outDist (n m : ℕ) (μ : Fin m → ℚ)
    (f : (Fin n → ℚ) → Fin m → Fin n) (P : Fin n → ℚ) (ω : Fin n) : ℚ :=
  ∑ r, if f P r = ω then μ r else 0

/-- 给定距离界 δ 时，相关采样策略的正确性与误差保证。 -/
def corrOKAt (n m : ℕ) (μ : Fin m → ℚ)
    (f g : (Fin n → ℚ) → Fin m → Fin n) (ε : ℚ → ℚ) (δ : ℚ) : Prop :=
  ∀ P Q : Fin n → ℚ, isProb P → isProb Q → tvDist n P Q ≤ δ →
    (∀ ω, outDist n m μ f P ω = P ω) ∧
    (∀ ω, outDist n m μ g Q ω = Q ω) ∧
    (∑ r, if f P r ≠ g Q r then μ r else 0) ≤ ε δ

/-- Theorem 1.2 (thm:corr-samp): 存在误差至多 2δ/(1+δ) 的相关采样策略。 -/
def claim_1 : Prop :=
  ∀ n : ℕ, ∃ (m : ℕ) (μ : Fin m → ℚ)
      (f g : (Fin n → ℚ) → Fin m → Fin n) (ε : ℚ → ℚ),
    isProb μ ∧
    (∀ δ : ℚ, 0 ≤ δ → δ ≤ 1 → ε δ ≤ 2 * δ / (1 + δ)) ∧
    (∀ δ : ℚ, 0 ≤ δ → δ ≤ 1 → corrOKAt n m μ f g ε δ)

/-- Theorem 1.3 (thm:main): 误差下界 2δ/(1+δ)-γ 对所有充分大的 n 成立。 -/
def claim_2 : Prop :=
  ∀ (δ γ : ℚ), 0 < δ → δ < 1 → 0 < γ → γ < 1 →
    ∃ N : ℕ, ∀ n ≥ N, ∀ (m : ℕ) (μ : Fin m → ℚ),
      isProb μ →
      ∀ (f g : (Fin n → ℚ) → Fin m → Fin n) (ε : ℚ → ℚ),
        corrOKAt n m μ f g ε δ → ε δ ≥ 2 * δ / (1 + δ) - γ

/-- 子集 A ⊆ Fin n 的 D_p 乘积权重。 -/
noncomputable def setWeight (n : ℕ) (p : ℚ) (A : Fin n → Bool) : ℚ :=
  ∏ i, if A i then p else 1 - p

/-- 约束一致策略 (f,g) 在乘积分布 D_p 下的分歧概率。 -/
noncomputable def caErr (n : ℕ) (p : ℚ)
    (f g : (Fin n → Bool) → Fin n) : ℚ :=
  ∑ A, ∑ B, setWeight n p A * setWeight n p B * (if f A ≠ g B then 1 else 0)

/-- Lemma 2.2 (le:prod_opt): D_p 下约束一致策略的误差下界 2(1-p)/(2-p)。 -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (p : ℚ), 0 ≤ p → p ≤ 1 →
    ∀ (f g : (Fin n → Bool) → Fin n),
      (∀ A : Fin n → Bool, (∃ i, A i = true) → A (f A) = true) →
      (∀ B : Fin n → Bool, (∃ i, B i = true) → B (g B) = true) →
      caErr n p f g ≥ 2 * (1 - p) / (2 - p)

/-- Theorem 3.3 (thm:rivest): 存在误差 ≤ 1-1/max(a,b) 的受限相关采样策略。 -/
def claim_4 : Prop :=
  ∀ (a b : ℕ), a ≥ 1 → b ≥ 1 →
    ∃ (m : ℕ) (μ : Fin m → ℚ)
      (f g : (Fin (a + b - 1) → ℚ) → Fin m → Fin (a + b - 1)) (err : ℚ),
    isProb μ ∧ err ≤ 1 - 1 / ((max a b : ℕ) : ℚ) ∧
    (∀ A B : Finset (Fin (a + b - 1)),
        A.card = a → B.card = b → (A ∩ B).card = 1 →
      (∀ ω, outDist (a + b - 1) m μ f (flatDist (a + b - 1) A) ω =
             flatDist (a + b - 1) A ω) ∧
      (∀ ω, outDist (a + b - 1) m μ g (flatDist (a + b - 1) B) ω =
             flatDist (a + b - 1) B ω) ∧
      (∑ r, if f (flatDist (a + b - 1) A) r ≠ g (flatDist (a + b - 1) B) r
             then μ r else 0) ≤ err)

/-- Theorem 3.5 (thm:opt_large_inter): a=b, ℓ=a-1, n≥a+1 时的误差下界。 -/
def claim_5 : Prop :=
  ∀ (a n : ℕ), a ≥ 1 → n ≥ a + 1 →
    ∀ (m : ℕ) (μ : Fin m → ℚ), isProb μ →
    ∀ (f g : (Fin n → ℚ) → Fin m → Fin n) (err : ℚ),
      (∀ A B : Finset (Fin n), A.card = a → B.card = a → (A ∩ B).card = a - 1 →
        (∀ ω, outDist n m μ f (flatDist n A) ω = flatDist n A ω) ∧
        (∀ ω, outDist n m μ g (flatDist n B) ω = flatDist n B ω) ∧
        (∑ r, if f (flatDist n A) r ≠ g (flatDist n B) r then μ r else 0) ≤ err) →
      err ≥ 1 - ((a - 1 : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)

end Audit.A3966
