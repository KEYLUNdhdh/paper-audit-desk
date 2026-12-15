import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3964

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

/-- Fact 2.3：平坦分布的全变差距离等于 1-|A∩B|/max(|A|,|B|)。 -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (A B : Finset (Fin n)), 0 < A.card → 0 < B.card →
    tvDist n (flatDist n A) (flatDist n B) =
      1 - ((A ∩ B).card : ℚ) / ((max A.card B.card : ℕ) : ℚ)

theorem prove_claim_1 : claim_1 := by
  intro n A B hA hB
  exact tv_flat n A B hA hB

/-- Lemma 3.6 (P. Hall)：有限二分图存在覆盖 L 的匹配，当且仅当每个 S 子集的邻点数不小于 |S|；照印刷版带上 |L|<=|R| 前提。 -/
def claim_2 : Prop :=
  ∀ (L R : Type) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R],
    Fintype.card L ≤ Fintype.card R →
    ∀ (r : L → R → Prop) [DecidableRel r],
      (∃ f : L → R, Function.Injective f ∧ ∀ l : L, r l (f l)) ↔
        ∀ S : Finset L, S.card ≤ (Finset.univ.filter (fun b : R => ∃ l ∈ S, r l b)).card

theorem prove_claim_2 : claim_2 := by
  intro L R _ _ _ _ hcard r _
  exact (Fintype.all_card_le_filter_rel_iff_exists_injective r).symm

end Audit.A3964
