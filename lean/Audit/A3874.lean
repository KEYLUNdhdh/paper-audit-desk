import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3874

/-- 有限集上的平坦分布：在集合 A 上均匀，其余处为 0。 -/
noncomputable def flatDist (n : ℕ) (A : Finset (Fin n)) (ω : Fin n) : ℚ :=
  if ω ∈ A then (A.card : ℚ)⁻¹ else 0

/-- 两个有理值分布的全变差距离。 -/
noncomputable def tvDist (n : ℕ) (P Q : Fin n → ℚ) : ℚ :=
  (2 : ℚ)⁻¹ * ∑ ω, |P ω - Q ω|

lemma sum_flat (n : ℕ) (A : Finset (Fin n)) (hA : 0 < A.card) :
    (∑ ω : Fin n, flatDist n A ω) = 1 := by
  unfold flatDist
  simp [hA.ne']

lemma flat_nonneg (n : ℕ) (A : Finset (Fin n)) (ω : Fin n) : 0 ≤ flatDist n A ω := by
  unfold flatDist
  split <;> positivity

lemma abs_eq_add_sub_two_min {x y : ℚ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    |x - y| = x + y - 2 * min x y := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · have hyx : y ≤ x := le_of_not_ge h
    rw [min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    ring

lemma geom_bound (n : ℕ) (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ((Finset.range n).sum fun i => q ^ i) ≤ (1 - q)⁻¹ := by
  have h := geom_sum_mul q n
  have h2 : (1 - q) * ((Finset.range n).sum fun i => q ^ i) = 1 - q ^ n := by
    nlinarith
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  have hpow : 0 ≤ q ^ n := pow_nonneg hq0 n
  have hle : (1 - q) * ((Finset.range n).sum fun i => q ^ i) ≤ 1 := by
    rw [h2]
    linarith
  have hres := (le_inv_mul_iff₀ hp).mpr (by simpa [mul_comm] using hle)
  simpa [mul_one] using hres

lemma min_flat (n : ℕ) (A B : Finset (Fin n)) (hA : 0 < A.card) (hB : 0 < B.card) (ω : Fin n) :
    min (flatDist n A ω) (flatDist n B ω) =
      if ω ∈ A ∩ B then ((max A.card B.card : ℕ) : ℚ)⁻¹ else 0 := by
  unfold flatDist
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
  · have hpa : (0 : ℚ) < (A.card : ℚ) := by exact_mod_cast hA
    have hpb : (0 : ℚ) < (B.card : ℚ) := by exact_mod_cast hB
    by_cases hab : A.card ≤ B.card
    · have hinv : ((B.card : ℚ)⁻¹) ≤ ((A.card : ℚ)⁻¹) := by
        exact (inv_le_inv₀ hpb hpa).2 (by exact_mod_cast hab)
      have habQ : (A.card : ℚ) ≤ (B.card : ℚ) := by exact_mod_cast hab
      rw [min_eq_right hinv]
      simp [Nat.cast_max, max_eq_right habQ]
    · have hba : B.card ≤ A.card := le_of_not_ge hab
      have hinv : ((A.card : ℚ)⁻¹) ≤ ((B.card : ℚ)⁻¹) := by
        exact (inv_le_inv₀ hpa hpb).2 (by exact_mod_cast hba)
      have hbaQ : (B.card : ℚ) ≤ (A.card : ℚ) := by exact_mod_cast hba
      rw [min_eq_left hinv]
      simp [Nat.cast_max, max_eq_left hbaQ]

lemma tv_flat (n : ℕ) (A B : Finset (Fin n)) (hA : 0 < A.card) (hB : 0 < B.card) :
    tvDist n (flatDist n A) (flatDist n B) =
      1 - ((A ∩ B).card : ℚ) / ((max A.card B.card : ℕ) : ℚ) := by
  have hsum_min : (∑ ω : Fin n, min (flatDist n A ω) (flatDist n B ω)) =
      ((A ∩ B).card : ℚ) * ((max A.card B.card : ℕ) : ℚ)⁻¹ := by
    simp_rw [min_flat n A B hA hB]
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter fun ω : Fin n => ω ∈ A ∩ B) = A ∩ B := by
      ext ω
      simp
    rw [hf]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_abs : (∑ ω : Fin n, |flatDist n A ω - flatDist n B ω|) =
      2 - 2 * (((A ∩ B).card : ℚ) * ((max A.card B.card : ℕ) : ℚ)⁻¹) := by
    calc
      (∑ ω : Fin n, |flatDist n A ω - flatDist n B ω|)
          = ∑ ω : Fin n, (flatDist n A ω + flatDist n B ω -
              2 * min (flatDist n A ω) (flatDist n B ω)) := by
                apply Finset.sum_congr rfl
                intro ω hω
                exact abs_eq_add_sub_two_min (flat_nonneg n A ω) (flat_nonneg n B ω)
      _ = (∑ ω : Fin n, flatDist n A ω) + (∑ ω : Fin n, flatDist n B ω) -
              2 * (∑ ω : Fin n, min (flatDist n A ω) (flatDist n B ω)) := by
                rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 - 2 * (((A ∩ B).card : ℚ) * ((max A.card B.card : ℕ) : ℚ)⁻¹) := by
                rw [sum_flat n A hA, sum_flat n B hB, hsum_min]
                ring
  unfold tvDist
  rw [hsum_abs]
  ring

/-- Fact 2.3：平坦分布的全变差距离等于 Jaccard 型表达式 1-|A∩B|/max(|A|,|B|)。 -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (A B : Finset (Fin n)), 0 < A.card → 0 < B.card →
    tvDist n (flatDist n A) (flatDist n B) =
      1 - ((A ∩ B).card : ℚ) / ((max A.card B.card : ℕ) : ℚ)

theorem prove_claim_1 : claim_1 := by
  intro n A B hA hB
  exact tv_flat n A B hA hB

/-- Lemma 2.2 证明中使用的有限几何级数估计。 -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (p : ℚ), 0 < p → p < 1 →
    1 - p ^ 2 * ((Finset.range n).sum fun i => (1 - p) ^ (2 * i)) ≥
      2 * (1 - p) / (2 - p)

theorem prove_claim_2 : claim_2 := by
  intro n p hp0 hp1
  let q : ℚ := (1 - p) ^ 2
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q < 1 := by
    dsimp [q]
    nlinarith
  have hb := geom_bound n q hq0 hq1
  have hsum_eq : ((Finset.range n).sum fun i => (1 - p) ^ (2 * i)) =
      ((Finset.range n).sum fun i => q ^ i) := by
    dsimp [q]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_mul]
  rw [hsum_eq]
  have hmul := mul_le_mul_of_nonneg_left hb (sq_nonneg p)
  have h2p : (2 : ℚ) - p ≠ 0 := by nlinarith
  have hden : 1 - q = p * (2 - p) := by
    dsimp [q]
    ring
  have htarget : p ^ 2 * (1 - q)⁻¹ = p / (2 - p) := by
    rw [hden, mul_inv]
    field_simp [hp0.ne']
  rw [htarget] at hmul
  have hid : 2 * (1 - p) / (2 - p) + p / (2 - p) = 1 := by
    field_simp [h2p]
    ring
  linarith

/-- 单个参与者的输出分布：由共享随机源 r 的加权和给出。 -/
noncomputable def outDist (n m : ℕ) (μ : Fin m → ℚ)
    (f : (Fin n → ℚ) → Fin m → Fin n) (P : Fin n → ℚ) (ω : Fin n) : ℚ :=
  ∑ r, if f P r = ω then μ r else 0

/-- 一个 (有限共享随机源) 相关采样策略满足正确性与误差保证。 -/
def corrOK (n m : ℕ) (μ : Fin m → ℚ)
    (f g : (Fin n → ℚ) → Fin m → Fin n) (ε : ℚ → ℚ) (δ : ℚ) : Prop :=
  ∀ P Q : Fin n → ℚ, tvDist n P Q ≤ δ →
    (∀ ω, outDist n m μ f P ω = P ω) ∧
    (∀ ω, outDist n m μ g Q ω = Q ω) ∧
    (∑ r, if f P r ≠ g Q r then μ r else 0) ≤ ε δ

/-- Theorem 1.3（主结果）：误差下界 2δ/(1+δ)-γ 对所有充分大的 n 成立。 -/
def claim_3 : Prop :=
  ∀ (δ γ : ℚ), 0 < δ → δ < 1 → 0 < γ → γ < 1 →
    ∃ N : ℕ, ∀ n ≥ N, ∀ (m : ℕ) (μ : Fin m → ℚ),
      (∀ r, 0 ≤ μ r) → (∑ r, μ r) = 1 →
      ∀ (f g : (Fin n → ℚ) → Fin m → Fin n) (ε : ℚ → ℚ),
        corrOK n m μ f g ε δ → ε δ ≥ 2 * δ / (1 + δ) - γ

end Audit.A3874
