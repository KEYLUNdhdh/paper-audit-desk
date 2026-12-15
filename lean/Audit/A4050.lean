import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4050

open scoped BigOperators

/-- 记 s_k(y) 为初等对称均值：对 k 元子集 t 的乘积求平均，k 大于 n 时为空和。 -/
noncomputable def esymmMean (n : ℕ) (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ)⁻¹ *
    ((Finset.univ.filter (fun t : Finset (Fin n) => t.card = k)).sum fun t => (∏ i ∈ t, y i))

/-- 论文中的 attainable tuple：由某个实向量 y 的归一化初等对称均值给出。 -/
def attainable (n : ℕ) (s : Fin (n + 1) → ℝ) : Prop :=
  ∃ y : Fin n → ℝ, ∀ k : Fin (n + 1), s k = esymmMean n y k.val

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


/-- Lemma 2.1 (i)：可及元组在缩放下封闭。 -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (s : Fin (n + 1) → ℝ), attainable n s →
    ∀ lam : ℝ, attainable n (fun k => lam ^ k.val * s k)

theorem prove_claim_1 : claim_1 := by
  intro n s hs lam
  rcases hs with ⟨y, hy⟩
  refine ⟨fun i => lam * y i, ?_⟩
  intro k
  change lam ^ k.val * s k = esymmMean n (fun i => lam * y i) k.val
  rw [hy k]
  exact (esymmMean_smul n k.val y lam).symm


/-- s_0(y)=1（论文定义后的约定）。 -/
def claim_2 : Prop := ∀ (n : ℕ) (y : Fin n → ℝ), esymmMean n y 0 = 1

theorem prove_claim_2 : claim_2 := by
  intro n y
  unfold esymmMean
  simp only [Nat.choose_zero_right, Nat.cast_one, inv_one]
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp
  · intro b hb hne
    have hb0 : b.card = 0 := (Finset.mem_filter.mp hb).2
    exact False.elim (hne (Finset.card_eq_zero.mp hb0))
  · intro h
    simp at h

/-- s_n(y) = ∏ y_i（论文定义中 k=n 的情形）。 -/
def claim_3 : Prop := ∀ (n : ℕ) (y : Fin n → ℝ), esymmMean n y n = ∏ i, y i

theorem prove_claim_3 : claim_3 := by
  intro n y
  unfold esymmMean
  simp only [Nat.choose_self, Nat.cast_one, inv_one]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
  · simp
  · intro b hb hne
    have hbn : b.card = n := (Finset.mem_filter.mp hb).2
    have : b = Finset.univ := b.eq_univ_of_card (by simpa using hbn)
    exact False.elim (hne this)
  · intro h
    simp at h

/-- k>n 时 s_k(y)=0（论文定义：对 k 元子集求和为空）。 -/
def claim_4 : Prop := ∀ (n k : ℕ) (y : Fin n → ℝ), n < k → esymmMean n y k = 0

theorem prove_claim_4 : claim_4 := by
  intro n k y h
  simp [esymmMean, Nat.choose_eq_zero_of_lt h]


/- Theorem 1.1（Maclaurin type inequality）：存在与 n,k,ell 无关的绝对常数 C。 -/
def claim_5 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n k ell : ℕ) (s : Fin (n + 1) → ℝ), attainable n s →
      ∀ (hk : 1 ≤ k) (hke : k < ell) (hel : ell ≤ n),
      |s ⟨ell, Nat.lt_succ_of_le hel⟩| ^ (1 / (ell : ℝ)) ≤
        C * max (((ell : ℝ) / (k : ℝ)) ^ (1 / 2 : ℝ) * |s ⟨k, by omega⟩| ^ (1 / (k : ℝ)))
          (((ell : ℝ) / (k + 1 : ℝ)) ^ (1 / 2 : ℝ) * |s ⟨k + 1, by omega⟩| ^ (1 / (k + 1 : ℝ)))

/- Theorem 1.3（New inequality）：对任意 r>0 与 1≤ell≤n。 -/
def claim_6 : Prop :=
  ∀ (n : ℕ) (s : Fin (n + 1) → ℝ), attainable n s →
    ∀ (r : ℝ), 0 < r → ∀ (ell : ℕ), ∀ (hell1 : 1 ≤ ell) (hel : ell ≤ n),
      (∑ m : Fin (ell + 1), (Nat.choose ell m.val : ℝ) * |s ⟨m.val, by omega⟩| * r ^ m.val) ≥
        (1 + |s ⟨ell, Nat.lt_succ_of_le hel⟩| ^ (2 / (ell : ℝ)) * r ^ 2) ^ ((ell : ℝ) / 2)

end Audit.A4050
