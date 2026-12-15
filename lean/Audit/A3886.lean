import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3886

open scoped BigOperators

/-- Componentwise ReLU on a real vector. -/
def reluV {m : ℕ} (v : Fin m → ℝ) : Fin m → ℝ := fun i => max (v i) 0

/-- Lemma (theorem:mlp): there exist distinct finite multisets that any bias-free
    linear map followed by ReLU sums to the same vector. -/
def claim_1 : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ (X₁ X₂ : Multiset (Fin n → ℝ)), X₁ ≠ X₂ ∧
    ∀ (m : ℕ) (W : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)),
      (X₁.map (fun x => reluV (W x))).sum = (X₂.map (fun x => reluV (W x))).sum

lemma relu_homog_two (a : ℝ) : max a 0 + max a 0 = max (2 * a) 0 := by
  by_cases h : 0 ≤ a
  · rw [max_eq_left h, max_eq_left]
    · ring
    · nlinarith
  · have ha : a ≤ 0 := le_of_not_ge h
    rw [max_eq_right ha, max_eq_right]
    · ring
    · nlinarith

theorem prove_claim_1 : claim_1 := by
  let one : Fin 1 → ℝ := fun _ => 1
  let two : Fin 1 → ℝ := fun _ => 2
  refine ⟨1, by norm_num, ({one, one} : Multiset (Fin 1 → ℝ)), {two}, ?_, ?_⟩
  · intro h
    have hc := congrArg Multiset.card h
    simp [one, two] at hc
  · intro m W
    funext i
    simp [reluV]
    have hW : W two i = 2 * W one i := by
      have ht : two = (2 : ℝ) • one := by
        funext j
        simp [one, two]
      calc
        W two i = W ((2 : ℝ) • one) i := by rw [ht]
        _ = ((2 : ℝ) • W one) i := by rw [map_smul]
        _ = 2 * W one i := by simp
    rw [hW]
    exact relu_homog_two (W one i)

end Audit.A3886
