import Mathlib

set_option autoImplicit false

namespace Audit.A2568s27

noncomputable def eucSq {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ‖x i‖ ^ 2

noncomputable def opNorm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {y : ℝ | ∃ x : Fin n → ℂ, eucSq x = 1 ∧ y = Real.sqrt (eucSq (Matrix.mulVec T x))}

def IsCoordinateProjection {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ S : Finset (Fin n), P = Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0)

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ n : ℕ, ∀ T : Matrix (Fin n) (Fin n) ℂ,
      (∀ i : Fin n, T i i = 0) → Matrix.IsHermitian T →
      ∃ k : ℕ, (k : ℝ) = (6 / ε) ^ 4 ∧
        ∃ P : Fin k → Matrix (Fin n) (Fin n) ℂ,
          (∀ j : Fin k, IsCoordinateProjection (P j)) ∧
          (∑ j : Fin k, P j) = 1 ∧
          ∀ j : Fin k, opNorm (P j * T * P j) ≤ ε * opNorm T

end Audit.A2568s27
