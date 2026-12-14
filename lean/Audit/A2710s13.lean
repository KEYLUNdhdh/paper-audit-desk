import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s13

noncomputable def KLdiv {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, (x i * Real.log (x i / y i) - x i + y i)
noncomputable def innerVec {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i
noncomputable def Fstar {n : ℕ} (τ : ℝ) (a u : Fin n → ℝ) : ℝ := ⨆ z : Fin n → ℝ, (innerVec z u - τ * KLdiv z a)
noncomputable def Gstar {n : ℕ} (τ : ℝ) (b v : Fin n → ℝ) : ℝ := ⨆ x : Fin n → ℝ, (innerVec x v - τ * KLdiv x b)
def claim_1 : Prop := ∀ (n : ℕ) (hn : 2 ≤ n) (τ : ℝ) (hτ : 0 < τ) (a b u v : Fin n → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) → Fstar τ a u = τ * (∑ i, Real.exp (u i / τ) * a i) - (∑ i, a i * 1) ∧ Gstar τ b v = τ * (∑ i, Real.exp (v i / τ) * b i) - (∑ i, b i * 1)

end Audit.A2710s13
