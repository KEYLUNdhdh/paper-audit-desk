import Mathlib

set_option autoImplicit false

namespace Audit.A3039s4

open MeasureTheory

def FiniteMomentsAllOrders (m : ℕ) (μ : Measure (Fin m → ℝ)) : Prop :=
  ∀ k : ℕ, MemLp (fun x : Fin m → ℝ => x) (k : ENNReal) μ

def DensePolynomials {α ι : Type*} [MeasurableSpace α] [Fintype ι] (μ : Measure α) (evalPoly : MvPolynomial ι ℝ → α → ℝ) : Prop :=
  ∀ f : Lp ℝ 2 μ, ∀ ε : ℝ, 0 < ε → ∃ g : Lp ℝ 2 μ, dist f g < ε ∧ ∃ P : MvPolynomial ι ℝ, ∀ᵐ x ∂μ, (g : α → ℝ) x = evalPoly P x

def claim_1 : Prop :=
  ∀ (m n : ℕ) (μX : Measure (Fin m → ℝ)) (μY : Measure (Fin n → ℝ)) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY],
    FiniteMomentsAllOrders m μX →
    FiniteMomentsAllOrders n μY →
    DensePolynomials μX (fun P x => MvPolynomial.eval x P) →
    DensePolynomials μY (fun P x => MvPolynomial.eval x P) →
    DensePolynomials (μX.prod μY) (fun P z => MvPolynomial.eval (Sum.elim z.1 z.2) P)

end Audit.A3039s4
