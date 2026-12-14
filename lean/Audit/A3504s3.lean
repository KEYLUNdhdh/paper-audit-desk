import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s3

noncomputable def condProb2Fun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (P C1 C2 : Ω → ℝ) (v c1 c2 : ℝ) : ℝ :=
  ((μ {ω | P ω = v ∧ C1 ω = c1 ∧ C2 ω = c2}) / (μ {ω | C1 ω = c1 ∧ C2 ω = c2})).toReal
noncomputable def gammaFun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Pred A Y : Ω → ℝ) (a : ℝ) : ℝ × ℝ :=
  (condProb2Fun μ Pred A Y 1 a 0, condProb2Fun μ Pred A Y 1 a 1)
noncomputable def jointProb3Fun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (U V W : Ω → ℝ) (u v w : ℝ) : ℝ :=
  (μ {ω | U ω = u ∧ V ω = v ∧ W ω = w}).toReal
noncomputable def coeffForFun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Yhat A Y : Ω → ℝ) (ℓ : ℝ → ℝ → ℝ) (yh a : ℝ) : ℝ :=
  (ℓ 1 0 - ℓ 0 0) * jointProb3Fun μ Yhat A Y yh a 0 + (ℓ 1 1 - ℓ 0 1) * jointProb3Fun μ Yhat A Y yh a 1
noncomputable def constForFun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Yhat A Y : Ω → ℝ) (ℓ : ℝ → ℝ → ℝ) : ℝ :=
  ℓ 0 0 * (jointProb3Fun μ Yhat A Y 0 0 0 + jointProb3Fun μ Yhat A Y 0 1 0 + jointProb3Fun μ Yhat A Y 1 0 0 + jointProb3Fun μ Yhat A Y 1 1 0) + ℓ 0 1 * (jointProb3Fun μ Yhat A Y 0 0 1 + jointProb3Fun μ Yhat A Y 0 1 1 + jointProb3Fun μ Yhat A Y 1 0 1 + jointProb3Fun μ Yhat A Y 1 1 1)
noncomputable def coeffFun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Yhat A Y : Ω → ℝ) (ℓ : ℝ → ℝ → ℝ) : Fin 4 → ℝ :=
  fun i => if i = 0 then coeffForFun μ Yhat A Y ℓ 0 0 else if i = 1 then coeffForFun μ Yhat A Y ℓ 0 1 else if i = 2 then coeffForFun μ Yhat A Y ℓ 1 0 else coeffForFun μ Yhat A Y ℓ 1 1
def DerivedFromFun {Ω : Type} (Base A Pred : Ω → ℝ) : Prop :=
  ∃ (U : Ω → ℝ) (f : ℝ → ℝ → ℝ → ℝ), ∀ ω, Pred ω = f (Base ω) (A ω) (U ω)
def BinaryFun {Ω : Type} (P : Ω → ℝ) : Prop :=
  ∀ ω, P ω = 0 ∨ P ω = 1
noncomputable def EqualizedOddsFun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Pred A Y : Ω → ℝ) : Prop :=
  ∀ y : ℝ, y = 0 ∨ y = 1 → condProb2Fun μ Pred A Y 1 0 y = condProb2Fun μ Pred A Y 1 1 y
noncomputable def ExpectedLossFun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ℓ : ℝ → ℝ → ℝ) (Pred Y : Ω → ℝ) : ℝ :=
  ∫ ω, ℓ (Pred ω) (Y ω) ∂μ
def OptimalEqualizedOddsFun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ℓ : ℝ → ℝ → ℝ) (Pred A Y : Ω → ℝ) : Prop :=
  EqualizedOddsFun μ Pred A Y ∧ ∀ Q : Ω → ℝ, Measurable Q → BinaryFun Q → EqualizedOddsFun μ Q A Y → ExpectedLossFun μ ℓ Pred Y ≤ ExpectedLossFun μ ℓ Q Y
noncomputable def PolytopeFun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Yhat A Y : Ω → ℝ) (a : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0, 0), gammaFun μ Yhat A Y a, gammaFun μ (fun ω => 1 - Yhat ω) A Y a, (1, 1)}
noncomputable def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (Yhat A Y : Ω → ℝ) (ℓ : ℝ → ℝ → ℝ),
    Measurable Yhat → Measurable A → Measurable Y → BinaryFun Yhat → BinaryFun A → BinaryFun Y →
    (∃ c : Fin 4 → ℝ, c = coeffFun μ Yhat A Y ℓ ∧
      (∀ p : Fin 4 → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) → ∃ Yt : Ω → ℝ, Measurable Yt → BinaryFun Yt ∧ DerivedFromFun Yhat A Yt ∧
        condProb2Fun μ Yt Yhat A 1 0 0 = p 0 ∧ condProb2Fun μ Yt Yhat A 1 0 1 = p 1 ∧ condProb2Fun μ Yt Yhat A 1 1 0 = p 2 ∧ condProb2Fun μ Yt Yhat A 1 1 1 = p 3 ∧
        ExpectedLossFun μ ℓ Yt Y = constForFun μ Yhat A Y ℓ + ∑ i, c i * p i) ∧
      ∀ Yt : Ω → ℝ, DerivedFromFun Yhat A Yt ↔ (gammaFun μ Yt A Y 0 ∈ PolytopeFun μ Yhat A Y 0 ∧ gammaFun μ Yt A Y 1 ∈ PolytopeFun μ Yhat A Y 1)) ∧
    (∀ Yt : Ω → ℝ, Measurable Yt → BinaryFun Yt → DerivedFromFun Yhat A Yt → EqualizedOddsFun μ Yt A Y → gammaFun μ Yt A Y 0 ∈ PolytopeFun μ Yhat A Y 0 → gammaFun μ Yt A Y 1 ∈ PolytopeFun μ Yhat A Y 1 → OptimalEqualizedOddsFun μ ℓ Yt A Y)

end Audit.A3504s3
