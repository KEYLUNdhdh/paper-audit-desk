import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3987

/-- Lemma 7 中按坐标作用的 ReLU。 -/
def reluVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i => max (v i) 0

/-- Lemma 7：单层线性映射加 ReLU 聚合无法区分某些不同的有限多重集。 -/
def claim_1 : Prop :=
  ∃ (X₁ X₂ : Multiset ℝ), X₁ ≠ X₂ ∧
    ∀ (n : ℕ) (W : ℝ →ₗ[ℝ] (Fin n → ℝ)),
      (X₁.map (fun x => reluVec (W x))).sum = (X₂.map (fun x => reluVec (W x))).sum

lemma relu_smul_nonneg {n : ℕ} (x : ℝ) (hx : 0 ≤ x) (v : Fin n → ℝ) :
    reluVec (x • v) = x • reluVec v := by
  funext i
  simp only [reluVec, Pi.smul_apply, smul_eq_mul]
  rw [mul_max_of_nonneg (v i) 0 hx, mul_zero]

theorem prove_claim_1 : claim_1 := by
  refine ⟨Multiset.replicate 5 1, (2 : ℝ) ::ₘ (3 : ℝ) ::ₘ 0, ?_, ?_⟩
  · intro h
    have hc := congrArg Multiset.card h
    norm_num at hc
  · intro n W
    simp only [Multiset.map_replicate, Multiset.sum_replicate]
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero]
    have h2 : reluVec (W (2 : ℝ)) = (2 : ℝ) • reluVec (W 1) := by
      have hw : W (2 : ℝ) = (2 : ℝ) • W 1 := by simpa using (W.map_smul (2 : ℝ) (1 : ℝ))
      rw [hw]
      exact relu_smul_nonneg 2 (by norm_num) (W 1)
    have h3 : reluVec (W (3 : ℝ)) = (3 : ℝ) • reluVec (W 1) := by
      have hw : W (3 : ℝ) = (3 : ℝ) • W 1 := by simpa using (W.map_smul (3 : ℝ) (1 : ℝ))
      rw [hw]
      exact relu_smul_nonneg 3 (by norm_num) (W 1)
    rw [h2, h3]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, add_zero]
    ring

end Audit.A3987
