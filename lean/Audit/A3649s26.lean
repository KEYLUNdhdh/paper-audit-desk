import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s26

noncomputable def B1mat (n k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (k + 1) / (n - 1)], ![k + 1, k - (k + 1) / (n - 1)]]
noncomputable def B2mat (n k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (k - 1) / (n - 1)], ![k - 1, k - (k - 1) / (n - 1)]]
noncomputable def Pval (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ :=
  (x - B 0 0) * (x - B 1 1) - B 0 1 * B 1 0
noncomputable def C1val (n k : ℝ) : ℝ :=
  (n * k + 1) / n + 1 / (n * (k + 3))
noncomputable def C2val (n k : ℝ) : ℝ :=
  (n * k - 1) / n + 1 / (n * (k + 3))
def claim_1 : Prop :=
  ∀ (n k m mu : ℝ),
    n ≠ 0 →
    n - 1 ≠ 0 →
    k + 3 ≠ 0 →
    k + 2 ≠ 0 →
    k ≤ n - 2 →
    2 * m = n * k + 1 →
    (∃ u : Fin 2, True) →
    B1mat n k 0 0 = 0 ∧
    B1mat n k 0 1 = (k + 1) / (n - 1) ∧
    B1mat n k 1 0 = k + 1 ∧
    B1mat n k 1 1 = k - (k + 1) / (n - 1) ∧
    C1val n k = k + (k + 4) / (n * (k + 3)) ∧
    (0 ≤ Pval (B1mat n k) mu → Pval (B1mat n k) (C1val n k) < 0 →
      (k - (k + 1) / (n - 1)) / 2 ≤ mu →
      C1val n k < (k - (k + 1) / (n - 1)) / 2 ∨ C1val n k < mu) ∧
    B2mat n k 0 0 = 0 ∧
    B2mat n k 0 1 = (k - 1) / (n - 1) ∧
    B2mat n k 1 0 = k - 1 ∧
    B2mat n k 1 1 = k - (k - 1) / (n - 1) ∧
    C2val n k = k - (k + 1) / (n * (k + 2)) ∧
    (2 * m = n * k - 1 →
      0 ≤ Pval (B2mat n k) mu → Pval (B2mat n k) (C2val n k) < 0 →
      (k - (k - 1) / (n - 1)) / 2 ≤ mu →
      C2val n k < (k - (k - 1) / (n - 1)) / 2 ∨ C2val n k < mu)

end Audit.A3649s26
