import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s10

def SubGLe {α : Type*} (E : (α → ℝ) → ℝ) (Y Z : α → ℝ) (μ τ : ℝ) : Prop :=
  (E (fun w => Real.log (Y w / Z w)) ≤ μ) ∧
  (∀ w, Y w ≠ 0 → Z w ≠ 0) ∧
  (∀ lam : ℝ, E (fun w => Real.exp (lam * (Real.log (Y w / Z w) - E (fun v => Real.log (Y v / Z v))))) ≤ Real.exp (lam ^ 2 * τ ^ 2 / 2))
def AdjacentOne {n : ℕ} {U : Type*} (x y : Fin n → U) : Prop :=
  ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def DifferExactly {n : ℕ} {U : Type*} [DecidableEq U] (x y : Fin n → U) (s : ℕ) : Prop :=
  (Finset.univ.filter (fun j => x j ≠ y j)).card = s
def Sensitivity {n : ℕ} {U : Type*} (f : (Fin n → U) → ℝ) (Δf : ℝ) : Prop :=
  ∀ x y, AdjacentOne x y → |f x - f y| ≤ Δf
def GaussianMechanism {n : ℕ} {U : Type*} (M : (Fin n → U) → ℝ → ℝ) (f : (Fin n → U) → ℝ) (σ : ℝ) : Prop :=
  ∀ x o, M x o = Real.exp (-((o - f x) ^ 2) / (2 * σ ^ 2)) / (σ * Real.sqrt (2 * Real.pi))
def claim_1 : Prop :=
  ∀ (n : ℕ) (U : Type*) [DecidableEq U] (E : (ℝ → ℝ) → ℝ) (M : (Fin n → U) → ℝ → ℝ)
    (f : (Fin n → U) → ℝ) (Δf σ : ℝ) (s : ℕ),
    0 ≤ Δf → 0 < σ → Sensitivity f Δf → GaussianMechanism M f σ →
    ∀ x y, DifferExactly x y s →
      SubGLe E (M x) (M y) (((s : ℝ) * Δf / σ) ^ 2 / 2) ((s : ℝ) * Δf)

end Audit.A3633s10
