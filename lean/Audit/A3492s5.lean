import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s5

noncomputable def claim_1 : Prop :=
  ∀ (m : ℝ),
  m ≥ 1 →
  (∀ (S₁ : ℝ → ℝ),
   (∀ (T : ℕ) (A : Fin T → ℝ) (B : Fin T → ℝ),
    (∀ i j : Fin T, i < j → A i < A j) →
    (∀ i j : Fin T, i < j → B i ≥ B j) →
    (∑ i : Fin T, |A i - B i|) ≥ m →
    (T : ℝ) ≥ S₁ m) →
   S₁ m ≤ Real.sqrt (5 * m)) ∧
  (∀ (S₂ : ℝ → ℝ),
   (∀ (T : ℕ) (A : Fin T → ℝ) (B : Fin T → ℝ),
    (∀ i j : Fin T, i < j → A i < A j) →
    (∀ i j : Fin T, i < j → B i ≥ B j) →
    (∑ i : Fin T, (A i - B i) ^ 2) ≥ m →
    (T : ℝ) ≥ S₂ m) →
   S₂ m ≤ (14 * m) ^ ((1 : ℝ) / 3))

end Audit.A3492s5
