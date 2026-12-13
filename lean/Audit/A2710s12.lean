import Mathlib

set_option autoImplicit false

namespace Audit.A2710s12

noncomputable def KLvec {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (x i * Real.log (x i / y i) - x i + y i)
noncomputable def rowSum {n : ℕ} (X : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, X i j
noncomputable def colSum {n : ℕ} (X : Fin n → Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i, X i j
noncomputable def innerM {n : ℕ} (C X : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * X i j
noncomputable def entH {n : ℕ} (X : Fin n → Fin n → ℝ) : ℝ :=
  - ∑ i, ∑ j, X i j * (Real.log (X i j) - 1)
noncomputable def gFun {n : ℕ} (C : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) (tau eta : ℝ) (X : Fin n → Fin n → ℝ) : ℝ :=
  innerM C X - eta * entH X + tau * KLvec (rowSum X) a + tau * KLvec (colSum X) b
def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (a b : Fin n → ℝ), (∀ i, 0 < a i) → (∀ j, 0 < b j) →
  ∀ (C : Fin n → Fin n → ℝ), ∀ (tau : ℝ), 0 < tau →
  ∀ (eta : ℝ), 0 < eta →
  ∃ mu : ℝ, 0 < mu ∧
    ∀ (X Y : Fin n → Fin n → ℝ),
      (∀ i j, 0 ≤ X i j) → (∀ i j, 0 ≤ Y i j) →
      ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
      gFun C a b tau eta (fun i j => t * X i j + (1 - t) * Y i j) ≤
        t * gFun C a b tau eta X + (1 - t) * gFun C a b tau eta Y -
          mu / 2 * t * (1 - t) * (∑ i, ∑ j, (X i j - Y i j) ^ 2)

end Audit.A2710s12
