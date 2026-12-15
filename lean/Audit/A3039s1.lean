import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3039s1

noncomputable def WassersteinConv {k : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (xseq : ℕ → Fin k → ℕ → ℝ)
    (X : Ω → Fin k → ℝ) : Prop :=
  ∀ f : (Fin k → ℝ) → ℝ, Continuous f →
    (∃ C : ℝ, ∃ p : ℕ, 1 ≤ p ∧ ∀ y : Fin k → ℝ, |f y| ≤ C * (1 + ‖y‖ ^ p)) →
    Filter.Tendsto
      (fun (n : ℕ) => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (fun j => xseq n j i))
      Filter.atTop (nhds (∫ ω, f (X ω) ∂μ))

noncomputable def GenWigner {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (W : ℕ → Ω → ℕ → ℕ → ℝ) (S : ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ n ω i j, W n ω i j = W n ω j i) ∧
  (∀ n, ProbabilityTheory.iIndepFun
    (fun p : {p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.1 < n ∧ p.2 < n} =>
      fun ω => W n ω p.val.1 p.val.2) μ) ∧
  (∀ n i j, i < n → j < n →
    (∫ ω, W n ω i j ∂μ = 0) ∧
    (∫ ω, (W n ω i j) ^ 2 ∂μ = (n : ℝ)⁻¹ * S n i j) ∧
    ∀ p : ℕ, 3 ≤ p → MeasureTheory.Integrable (fun ω => |W n ω i j| ^ p) μ) ∧
  (∀ p : ℕ, 3 ≤ p → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ i j, i < n → j < n →
      (n : ℝ) * ∫ ω, |W n ω i j| ^ p ∂μ < ε) ∧
  (∃ C : ℝ, 0 < C ∧
    (∀ n i j, i < n → j < n → S n i j ≤ C) ∧
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (n : ℕ) in Filter.atTop, ∀ i, i < n →
        |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, S n i j - 1| < ε)

noncomputable def UnalignedProfile {k : ℕ} (xseq : ℕ → Fin k → ℕ → ℝ)
    (S : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ q : MvPolynomial (Fin k) ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ i, i < n →
      |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
          MvPolynomial.eval (fun t => xseq n t j) q * S n i j -
        ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
          MvPolynomial.eval (fun t => xseq n t j) q) *
        ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, S n i j)| < ε

noncomputable def IsTreeEdges {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : Finset (ι × ι)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) ∧
  E.card + 1 = Fintype.card ι ∧
  ∀ a b : ι, Relation.ReflTransGen (fun u v => (u, v) ∈ E ∨ (v, u) ∈ E) a b

noncomputable def TNVal {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : Finset (ι × ι)) (q : ι → MvPolynomial (Fin k) ℝ)
    (A : ℕ → ℕ → ℕ → ℝ) (xseq : ℕ → Fin k → ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : ι → Fin n,
    (∏ v, MvPolynomial.eval (fun j => xseq n j (i v : ℕ)) (q v)) *
    ∏ e ∈ E, A n (i e.1 : ℕ) (i e.2 : ℕ)

noncomputable def claim_1 : Prop :=
  ∀ (k : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → Fin k → ℝ) (xproc : Ω → ℕ → Fin k → ℕ → ℝ)
    (W : ℕ → Ω → ℕ → ℕ → ℝ) (S : ℕ → ℕ → ℕ → ℝ),
    Measurable X →
    (∀ n j i, Measurable (fun ω => xproc ω n j i)) →
    (∀ n i j, Measurable (fun ω => W n ω i j)) →
    GenWigner μ W S →
    ProbabilityTheory.IndepFun
      (fun ω => fun n i j => W n ω i j)
      (fun ω => fun n j i => xproc ω n j i) μ →
    (∀ m : ℕ, MeasureTheory.Integrable (fun ω => ‖X ω‖ ^ m) μ) →
    (∀ᵐ ω ∂μ, WassersteinConv μ (xproc ω) X) →
    (∀ᵐ ω ∂μ, UnalignedProfile (xproc ω) S) →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (E : Finset (ι × ι)) (q : ι → MvPolynomial (Fin k) ℝ),
      IsTreeEdges E →
      ∀ᵐ ω ∂μ, Filter.Tendsto
        (fun (n : ℕ) => TNVal E q (fun (n : ℕ) i j => (n : ℝ)⁻¹ * S n i j) (xproc ω) n)
        Filter.atTop
        (nhds (∏ v, ∫ ω', MvPolynomial.eval (X ω') (q v) ∂μ))

end Audit.A3039s1
