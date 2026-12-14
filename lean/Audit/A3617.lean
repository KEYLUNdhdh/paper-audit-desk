import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3617

/-- 记 s_k(y) 为初等对称均值：对 k 元子集 t 的乘积求平均，k 大于 n 时为空和。 -/
noncomputable def esymmMean (n : ℕ) (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ)⁻¹ *
    ((Finset.univ.filter (fun t : Finset (Fin n) => t.card = k)).sum fun t => (∏ i ∈ t, y i))

/-- Lemma 2.1 (i)：缩放。对任意实数 lam，元组 (s_0, lam*s_1, ..., lam^n*s_n) 可由 y 逐坐标乘以 lam 得到。 -/
def claim_1 : Prop :=
  ∀ (n k : ℕ) (_hk : k ≤ n) (y : Fin n → ℝ) (lam : ℝ),
    esymmMean n (fun i => lam * y i) k = lam ^ k * esymmMean n y k

theorem prove_claim_1 : claim_1 := by
  intro n k hk y lam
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

end Audit.A3617
