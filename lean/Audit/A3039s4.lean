import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3039s4

def FiniteMoments (k : ℕ) (μ : MeasureTheory.Measure (Fin k → ℝ)) : Prop :=
  ∀ p : ℕ, MeasureTheory.Integrable (fun x => ‖x‖ ^ p) μ

def DensePoly (k : ℕ) (μ : MeasureTheory.Measure (Fin k → ℝ)) : Prop :=
  ∀ (f : (Fin k → ℝ) → ℝ), MeasureTheory.MemLp f 2 μ → ∀ ε : ℝ, 0 < ε →
    ∃ P : MvPolynomial (Fin k) ℝ,
      MeasureTheory.eLpNorm (fun x => f x - MvPolynomial.eval x P) 2 μ <
        ENNReal.ofReal ε

def DensePolyProd (m n : ℕ)
    (μ : MeasureTheory.Measure ((Fin m → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ (f : ((Fin m → ℝ) × (Fin n → ℝ)) → ℝ), MeasureTheory.MemLp f 2 μ →
    ∀ ε : ℝ, 0 < ε →
    ∃ P : MvPolynomial (Fin m ⊕ Fin n) ℝ,
      MeasureTheory.eLpNorm
        (fun x => f x - MvPolynomial.eval (Sum.elim x.1 x.2) P) 2 μ <
        ENNReal.ofReal ε

def claim_1 : Prop :=
  ∀ (m n : ℕ) (μX : MeasureTheory.Measure (Fin m → ℝ))
    (μY : MeasureTheory.Measure (Fin n → ℝ)),
    MeasureTheory.IsProbabilityMeasure μX →
    MeasureTheory.IsProbabilityMeasure μY →
    FiniteMoments m μX →
    FiniteMoments n μY →
    DensePoly m μX →
    DensePoly n μY →
    DensePolyProd m n (μX.prod μY)

end Audit.A3039s4
