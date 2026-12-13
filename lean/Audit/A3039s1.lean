import Mathlib

set_option autoImplicit false

namespace Audit.A3039s1

noncomputable def valT {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (E : Finset (V × V)) (q : V → MvPolynomial (Fin k) ℝ)
    (A : Fin n → Fin n → ℝ) (x : Fin k → Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : V → Fin n,
    (∏ v, MvPolynomial.eval (fun j => x j (i v)) (q v)) *
      (∏ e ∈ E, A (i e.1) (i e.2))

def WConvHyp {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → Fin k → ℝ)
    (x : ∀ n : ℕ, Ω → Fin k → Fin n → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ p : ℕ, 1 ≤ p → ∀ f : (Fin k → ℝ) → ℝ, Continuous f →
    (∃ C : ℝ, 0 < C ∧ ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ p)) →
    Filter.Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f (fun j => x n ω j i))
      Filter.atTop (nhds (∫ ω', f (X ω') ∂μ))

def FiniteMomentsHyp {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → Fin k → ℝ) : Prop :=
  ∀ m : ℕ, MeasureTheory.Integrable (fun ω => ‖X ω‖ ^ m) μ

def GenWignerHyp {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (W : ∀ n : ℕ, Ω → Fin n → Fin n → ℝ) (S : ∀ n : ℕ, Fin n → Fin n → ℝ) : Prop :=
  (∀ n : ℕ, ∀ ω, ∀ i j, W n ω i j = W n ω j i) ∧
  (∀ n : ℕ, ∀ s : Finset (Fin n × Fin n), (∀ p ∈ s, p.1 ≤ p.2) →
    ∫ ω, ∏ p ∈ s, W n ω p.1 p.2 ∂μ = ∏ p ∈ s, ∫ ω, W n ω p.1 p.2 ∂μ) ∧
  (∀ n : ℕ, ∀ i j, (∫ ω, W n ω i j ∂μ) = 0 ∧
    (∫ ω, (W n ω i j) ^ 2 ∂μ) = S n i j / n) ∧
  (∀ p : ℕ, 3 ≤ p → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ i j,
    (n : ℝ) * (∫ ω, |W n ω i j| ^ p ∂μ) < ε) ∧
  (∃ C : ℝ, 0 < C ∧ (∀ n : ℕ, ∀ i j, S n i j ≤ C) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin n,
      |(n : ℝ)⁻¹ * ∑ j, S n i j - 1| < ε)

def IndepWXHyp {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (W : ∀ n : ℕ, Ω → Fin n → Fin n → ℝ)
    (x : ∀ n : ℕ, Ω → Fin k → Fin n → ℝ) : Prop :=
  ∀ n : ℕ, ∀ s : Finset (Fin n × Fin n), ∀ t : Finset (Fin k × Fin n),
    (∫ ω, (∏ p ∈ s, W n ω p.1 p.2) * (∏ p ∈ t, x n ω p.1 p.2) ∂μ) =
      (∫ ω, ∏ p ∈ s, W n ω p.1 p.2 ∂μ) *
        (∫ ω, ∏ p ∈ t, x n ω p.1 p.2 ∂μ)

def UnalignedHyp {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (S : ∀ n : ℕ, Fin n → Fin n → ℝ)
    (x : ∀ n : ℕ, Ω → Fin k → Fin n → ℝ) : Prop :=
  ∀ q : MvPolynomial (Fin k) ℝ, ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin n,
      |(n : ℝ)⁻¹ * (∑ j, MvPolynomial.eval (fun t => x n ω t j) q * S n i j) -
        ((n : ℝ)⁻¹ * ∑ j, MvPolynomial.eval (fun t => x n ω t j) q) *
          ((n : ℝ)⁻¹ * ∑ j, S n i j)| < ε

def claim_1 : Prop :=
  ∀ (k : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → Fin k → ℝ)
    (x : ∀ n : ℕ, Ω → Fin k → Fin n → ℝ)
    (W : ∀ n : ℕ, Ω → Fin n → Fin n → ℝ)
    (S : ∀ n : ℕ, Fin n → Fin n → ℝ),
    Measurable X →
    (∀ n : ℕ, ∀ j i, Measurable (fun ω => x n ω j i)) →
    (∀ n : ℕ, ∀ i j, Measurable (fun ω => W n ω i j)) →
    WConvHyp μ X x →
    FiniteMomentsHyp μ X →
    GenWignerHyp μ W S →
    IndepWXHyp μ W x →
    UnalignedHyp μ S x →
    ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (E : Finset (V × V)) (q : V → MvPolynomial (Fin k) ℝ),
      (SimpleGraph.fromEdgeSet (Set.image (fun p : V × V => Sym2.mk p.1 p.2) (↑E : Set (V × V)))).IsTree →
      ∀ᵐ ω ∂μ, Filter.Tendsto
        (fun n : ℕ => valT n E q (fun i j => S n i j / (n : ℝ)) (fun j i => x n ω j i))
        Filter.atTop
        (nhds (∏ v, ∫ ω', MvPolynomial.eval (X ω') (q v) ∂μ))

end Audit.A3039s1
