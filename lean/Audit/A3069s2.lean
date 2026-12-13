import Mathlib

set_option autoImplicit false

namespace Audit.A3069s2

noncomputable def finMI {X Y : Type} [Fintype X] [Fintype Y] (p : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p x y * Real.logb 2 (p x y / ((∑ y', p x y') * (∑ x', p x' y)))
noncomputable def genMI {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : MeasureTheory.Measure Ω) (U : Ω → X) (V : Ω → Y) : ℝ :=
  ⨆ (n : ℕ) (a : Ω → Fin (n + 1)) (b : Ω → Fin (n + 1)) (_ : Measurable a) (_ : Measurable b),
    finMI (fun i j => (P {ω | a ω = i ∧ b ω = j}).toReal)
noncomputable def claim_1 : Prop :=
  ∀ (Ω X Y : Type) [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype X] [Fintype Y]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (Xn : ℕ → Ω → X) (Yn : ℕ → Ω → Y) (U : Ω → X) (V : Ω → Y),
    (∀ n, Measurable (Xn n)) → (∀ n, Measurable (Yn n)) → Measurable U → Measurable V →
    (∀ x y, Filter.Tendsto (fun n => (P {ω | Xn n ω = x ∧ Yn n ω = y}).toReal) Filter.atTop
      (nhds (P {ω | U ω = x ∧ V ω = y}).toReal)) →
    Filter.Tendsto (fun n => genMI P (Xn n) (Yn n)) Filter.atTop (nhds (genMI P U V))

end Audit.A3069s2
