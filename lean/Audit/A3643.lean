import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3643

/-- 记 s_k(y) 为初等对称均值：对 k 元子集 t 的乘积求平均，k 大于 n 时为空和。 -/
noncomputable def esymmMean (n : ℕ) (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ)⁻¹ *
    ((Finset.univ.filter (fun t : Finset (Fin n) => t.card = k)).sum fun t => (∏ i ∈ t, y i))

/-- 可及元组：存在实数 y_1,...,y_n，使每个分量 s_k 等于对应的初等对称均值。 -/
def Attainable (n : ℕ) (s : Fin (n + 1) → ℝ) : Prop :=
  ∃ y : Fin n → ℝ, ∀ k : Fin (n + 1), s k = esymmMean n y (k : ℕ)

/-- 论文证明中的齐次性恒等式：s_k(lam*y) = lam^k * s_k(y)。 -/
theorem esymmMean_smul (n k : ℕ) (y : Fin n → ℝ) (lam : ℝ) :
    esymmMean n (fun i => lam * y i) k = lam ^ k * esymmMean n y k := by
  unfold esymmMean
  calc
    (Nat.choose n k : ℝ)⁻¹ *
        ((Finset.univ.filter (fun t : Finset (Fin n) => t.card = k)).sum
          fun t => (∏ i ∈ t, lam * y i))
        = (Nat.choose n k : ℝ)⁻¹ *
        ((Finset.univ.filter (fun t : Finset (Fin n) => t.card = k)).sum
          fun t => lam ^ k * ∏ i ∈ t, y i) := by
            congr 1
            apply Finset.sum_congr rfl
            intro t ht
            simp only [Finset.mem_filter] at ht
            rw [Finset.prod_mul_distrib]
            simp [ht.2]
    _ = (Nat.choose n k : ℝ)⁻¹ *
        (lam ^ k *
        ((Finset.univ.filter (fun t : Finset (Fin n) => t.card = k)).sum
          fun t => ∏ i ∈ t, y i)) := by
            simp_rw [Finset.mul_sum]
    _ = lam ^ k *
        ((Nat.choose n k : ℝ)⁻¹ *
        ((Finset.univ.filter (fun t : Finset (Fin n) => t.card = k)).sum
          fun t => ∏ i ∈ t, y i)) := by
            ring

/-- Lemma 2.1 (i)：对任意实数 lam，缩放后的元组 (s_0, lam*s_1, ..., lam^n*s_n) 仍然可及。 -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (lam : ℝ) (s : Fin (n + 1) → ℝ),
    Attainable n s → Attainable n (fun k => lam ^ (k : ℕ) * s k)

theorem prove_claim_1 : claim_1 := by
  intro n lam s hs
  rcases hs with ⟨y, hy⟩
  refine ⟨fun i => lam * y i, ?_⟩
  intro k
  rw [esymmMean_smul, ← hy k]

end Audit.A3643
