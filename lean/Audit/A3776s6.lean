import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3776s6

def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * ∑ j : Fin n, A i j * x j

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ (n m q : ℕ) (w R Z p p' : Fin m → ℝ)
      (α ε : ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
      (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (hμ : MeasureTheory.IsProbabilityMeasure μ)
      (Lt : Ω → Matrix (Fin n) (Fin n) ℝ),
      N0 ≤ n →
      (1 / Real.sqrt n) < ε →
      ε ≤ 1 →
      (q : ℝ) = 9 * C ^ 2 * n * Real.log n / ε ^ 2 →
      1 ≤ α →
      (∀ e : Fin m, 0 < w e) →
      (∀ e : Fin m, p' e = w e * Z e / ∑ e' : Fin m, w e' * Z e') →
      (∀ e : Fin m, p e = w e * R e / ∑ e' : Fin m, w e' * R e') →
      (∀ e : Fin m, R e / α ≤ Z e) →
      ∑ e : Fin m, w e * Z e ≤ α * ∑ e : Fin m, w e * R e →
      ENNReal.ofReal (1 / 2 : ℝ) ≤ μ {ω : Ω | ∀ x : Fin n → ℝ,
        (1 - ε * α) * quadForm (Lt ω) x ≤ quadForm L x ∧
        quadForm L x ≤ (1 + ε * α) * quadForm (Lt ω) x}

end Audit.A3776s6
