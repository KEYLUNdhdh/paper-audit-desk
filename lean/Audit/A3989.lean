import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3989

open scoped BigOperators

/- 一维 ReLU。 -/
def reluR (x : ℝ) : ℝ := max x 0

/- 标量情形：五个 1 与 {2,3} 的 ReLU 线性映射求和相同（论文附录的证明）。 -/
lemma relu_five (a : ℝ) :
    5 * reluR a = reluR (2 * a) + reluR (3 * a) := by
  by_cases h : 0 ≤ a
  · have h2 : 0 ≤ 2 * a := mul_nonneg (by norm_num) h
    have h3 : 0 ≤ 3 * a := mul_nonneg (by norm_num) h
    simp [reluR, max_eq_left h, max_eq_left h2, max_eq_left h3]
    ring
  · have ha : a < 0 := lt_of_not_ge h
    have h2 : 2 * a < 0 := mul_neg_of_pos_of_neg (by norm_num) ha
    have h3 : 3 * a < 0 := mul_neg_of_pos_of_neg (by norm_num) ha
    simp [reluR, max_eq_right (le_of_lt ha), max_eq_right (le_of_lt h2),
      max_eq_right (le_of_lt h3)]

/- Lemma 7：存在两个不同有限多重集 X₁={1,1,1,1,1}、X₂={2,3}，对任意线性映射 W，
   各坐标上 ReLU 后求和相同。 -/
def claim_1 : Prop :=
  ∃ X₁ X₂ : Multiset ℝ, X₁ ≠ X₂ ∧
    ∀ (m : ℕ) (W : ℝ →ₗ[ℝ] (Fin m → ℝ)),
      (X₁.map (fun x => fun i => reluR ((W x) i))).sum =
      (X₂.map (fun x => fun i => reluR ((W x) i))).sum

theorem prove_claim_1 : claim_1 := by
  let X₁ : Multiset ℝ := {1, 1, 1, 1, 1}
  let X₂ : Multiset ℝ := {2, 3}
  refine ⟨X₁, X₂, ?_, ?_⟩
  · intro h
    have hc := congrArg Multiset.card h
    norm_num [X₁, X₂] at hc
  · intro m W
    ext i
    have h2 : W (2 : ℝ) = (2 : ℝ) • W 1 := by
      simpa using (W.map_smul (2 : ℝ) (1 : ℝ))
    have h3 : W (3 : ℝ) = (3 : ℝ) • W 1 := by
      simpa using (W.map_smul (3 : ℝ) (1 : ℝ))
    have hi2 : (W (2 : ℝ)) i = 2 * (W 1) i := by simp [h2]
    have hi3 : (W (3 : ℝ)) i = 3 * (W 1) i := by simp [h3]
    simp [X₁, X₂, reluR, hi2, hi3]
    have h := relu_five ((W 1) i)
    simp [reluR] at h
    linarith

end Audit.A3989
