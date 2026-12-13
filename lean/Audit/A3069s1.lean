import Mathlib

set_option autoImplicit false

namespace Audit.A3069s1

noncomputable def finMI {X Y : Type} [Fintype X] [Fintype Y] (p : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p x y * Real.logb 2 (p x y / ((∑ y', p x y') * (∑ x', p x' y)))
noncomputable def genMI {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : MeasureTheory.Measure Ω) (U : Ω → X) (V : Ω → Y) : ℝ :=
  ⨆ (n : ℕ) (a : Ω → Fin (n + 1)) (b : Ω → Fin (n + 1)) (_ : Measurable a) (_ : Measurable b),
    finMI (fun i j => (P {ω | a ω = i ∧ b ω = j}).toReal)
noncomputable def claim_1 : Prop :=
  ∀ (Ω X Y Z : Type) [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (U : Ω → X) (V : Ω → Y) (f : Y → Z),
    Measurable U → Measurable V → Measurable f →
    genMI P U (f ∘ V) ≤ genMI P U V

end Audit.A3069s1
