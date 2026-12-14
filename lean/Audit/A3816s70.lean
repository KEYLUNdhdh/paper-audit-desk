import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s70

noncomputable def l2NormC {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖x i‖ ^ 2)

noncomputable def bilinearFormC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, x i * M i j * y j

noncomputable def operatorNorm22 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {t : ℝ | ∃ x y : Fin n → ℂ, x ≠ 0 ∧ y ≠ 0 ∧
    t = ‖bilinearFormC M x y‖ / (l2NormC x * l2NormC y)}

noncomputable def nearestSingularDist {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sInf {t : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℂ, Matrix.det X = 0 ∧
    t = operatorNorm22 (A - X)}

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℂ,
    Matrix.det A ≠ 0 →
    nearestSingularDist A = (operatorNorm22 (A⁻¹))⁻¹

end Audit.A3816s70
