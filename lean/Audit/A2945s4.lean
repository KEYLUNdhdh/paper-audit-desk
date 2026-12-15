import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2945s4

open MeasureTheory Real Filter Topology

def Graphon : Type :=
  { f : unitInterval × unitInterval → ℝ //
      Measurable f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ x y, f (x, y) = f (y, x) }

noncomputable def IpScalar (p u : ℝ) : ℝ :=
  (1 / 2) * (u * Real.log (u / p) + (1 - u) * Real.log ((1 - u) / (1 - p)))

noncomputable def IpFun (p : ℝ) (f : unitInterval × unitInterval → ℝ) : ℝ :=
  ∫ x : unitInterval, ∫ y : unitInterval, IpScalar p (f (x, y)) ∂ volume ∂ volume

noncomputable def IpGraphon (p : ℝ) (f : Graphon) : ℝ :=
  IpFun p f.1

noncomputable def TFun (f : unitInterval × unitInterval → ℝ) : ℝ :=
  (1 / 6) * ∫ x : unitInterval, ∫ y : unitInterval, ∫ z : unitInterval,
    f (x, y) * f (y, z) * f (z, x) ∂ volume ∂ volume ∂ volume

noncomputable def TGraphon (f : Graphon) : ℝ :=
  TFun f.1

noncomputable def phiFun (p t : ℝ) : ℝ :=
  ⨅ f : Graphon, ⨅ _ : t ≤ TGraphon f, IpGraphon p f

noncomputable def claim_1 : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    (ContinuousOn (phiFun p) (Set.Ico 0 (1 / 6))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (p ^ 3 / 6), phiFun p t = 0) ∧
    StrictMonoOn (phiFun p) (Set.Ioo (p ^ 3 / 6) (1 / 6)) ∧
    (∀ t s : ℝ, p ^ 3 / 6 < t → t < s → s < 1 / 6 →
      phiFun p t < (t / s) ^ ((1 : ℝ) / 3) * phiFun p s) ∧
    (∀ t : ℝ, t ∈ Set.Ioo (p ^ 3 / 6) (1 / 6) →
      (phiFun p t = ⨅ f : Graphon, ⨅ _ : TGraphon f = t, IpGraphon p f) ∧
      (∀ fn : ℕ → Graphon, (∀ n, t ≤ TGraphon (fn n)) →
        Filter.Tendsto (fun n => IpGraphon p (fn n)) Filter.atTop (𝓝 (phiFun p t)) →
        Filter.Tendsto (fun n => TGraphon (fn n)) Filter.atTop (𝓝 t)) ∧
      (∀ f : Graphon, t ≤ TGraphon f → IpGraphon p f = phiFun p t → TGraphon f = t))

end Audit.A2945s4
