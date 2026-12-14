import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s29

noncomputable def B1mat3 (n k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (k + 1) / (n - 1)], ![k + 1, k - (k + 1) / (n - 1)]]
noncomputable def Pval3 (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ :=
  (x - B 0 0) * (x - B 1 1) - B 0 1 * B 1 0
noncomputable def Cval3 (n k : ℝ) : ℝ :=
  (n * k + 1) / n + 1 / (n * (k + 3))
def claim_1 : Prop :=
  ∀ (n k m mu : ℝ),
    n ≠ 0 →
    n - 1 ≠ 0 →
    k + 3 ≠ 0 →
    0 ≤ k →
    4 ≤ n →
    k ≤ n - 2 →
    2 * m = n * k + 1 →
    Cval3 n k = k + (k + 4) / (n * (k + 3)) →
    B1mat3 n k 0 0 = 0 →
    B1mat3 n k 0 1 = (k + 1) / (n - 1) →
    B1mat3 n k 1 0 = k + 1 →
    B1mat3 n k 1 1 = k - (k + 1) / (n - 1) →
    0 ≤ Pval3 (B1mat3 n k) mu →
    Pval3 (B1mat3 n k) (Cval3 n k) < 0 →
    (k - (k + 1) / (n - 1)) / 2 ≤ mu →
    (k - (k + 1) / (n - 1)) / 2 ≤ Cval3 n k →
    Cval3 n k < mu

end Audit.A3649s29
