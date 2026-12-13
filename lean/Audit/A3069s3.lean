import Mathlib

set_option autoImplicit false

namespace Audit.A3069s3

noncomputable def finMI {X Y : Type} [Fintype X] [Fintype Y] (p : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p x y * Real.logb 2 (p x y / ((∑ y', p x y') * (∑ x', p x' y)))
noncomputable def genMI {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : MeasureTheory.Measure Ω) (U : Ω → X) (V : Ω → Y) : ℝ :=
  ⨆ (n : ℕ) (a : Ω → Fin (n + 1)) (b : Ω → Fin (n + 1)) (_ : Measurable a) (_ : Measurable b),
    finMI (fun i j => (P {ω | a ω = i ∧ b ω = j}).toReal)
noncomputable def claim_1 : Prop :=
  ∀ (Ω X Y Z : Type) [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype X] [Fintype Y] [Fintype Z]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z),
    Measurable U → Measurable V → Measurable W →
    (∀ x y z, (P {ω | W ω = z}).toReal ≠ 0 →
      (P {ω | U ω = x ∧ V ω = y ∧ W ω = z}).toReal / (P {ω | W ω = z}).toReal =
        ((P {ω | U ω = x ∧ W ω = z}).toReal / (P {ω | W ω = z}).toReal) *
        ((P {ω | V ω = y ∧ W ω = z}).toReal / (P {ω | W ω = z}).toReal)) →
    genMI P (fun ω => (U ω, V ω)) W ≤ genMI P U W + genMI P V W

end Audit.A3069s3
