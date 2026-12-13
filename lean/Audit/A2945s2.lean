import Mathlib

set_option autoImplicit false

namespace Audit.A2945s2

noncomputable def condProb {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (A B : Set Ω) : ℝ :=
  (μ (A ∩ B)).toReal / (μ B).toReal

noncomputable def condConvergesToPointMass {𝓦 Ω : Type} [MetricSpace 𝓦] [MeasurableSpace Ω]
    (μ : ℕ → MeasureTheory.Measure Ω) (G : ℕ → Ω → 𝓦) (F : Set 𝓦) (hstar : 𝓦) : Prop :=
  ∀ f : 𝓦 → ℝ, Continuous f →
    Filter.Tendsto
      (fun n : ℕ => (∫ ω, f (G n ω) ∂ ((μ n).restrict {ω | G n ω ∈ F})) /
        (μ n {ω | G n ω ∈ F}).toReal)
      Filter.atTop (nhds (f hstar))

noncomputable def claim_1 : Prop :=
  ∀ (𝓦 : Type) [MetricSpace 𝓦] [CompactSpace 𝓦] [MeasurableSpace 𝓦] [BorelSpace 𝓦]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (Ip : 𝓦 → ℝ) (hIp : LowerSemicontinuous Ip)
    (F : Set 𝓦) (hF : IsClosed F)
    (hinf1 : sInf (Ip '' interior F) = sInf (Ip '' F))
    (hinf2 : 0 < sInf (Ip '' F))
    (Ω : Type) [MeasurableSpace Ω]
    (μ : ℕ → MeasureTheory.Measure Ω)
    (hμ : ∀ n : ℕ, MeasureTheory.IsProbabilityMeasure (μ n))
    (G : ℕ → Ω → 𝓦) (hG : ∀ n : ℕ, Measurable (G n)),
    let Fstar : Set 𝓦 := {h | h ∈ F ∧ Ip h = sInf (Ip '' F)}
    (Fstar.Nonempty ∧ IsCompact Fstar) ∧
    (∀ ep : ℝ, 0 < ep → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      condProb (μ n) {ω | ep ≤ Metric.infDist (G n ω) Fstar} {ω | G n ω ∈ F} ≤
        Real.exp (-C * (n : ℝ) ^ 2)) ∧
    (∀ hstar : 𝓦, Fstar = {hstar} → condConvergesToPointMass μ G F hstar)

end Audit.A2945s2
