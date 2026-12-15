import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2945s5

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

noncomputable def claim_1 : Prop :=
  ∃ p0 : ℝ, 0 < p0 ∧ ∀ p : ℝ, 0 < p → p ≤ p0 →
    ∃ t' t'' : ℝ, p ^ 3 / 6 < t' ∧ t' < t'' ∧ t'' < 1 / 6 ∧
    (∀ t ∈ Set.Ioo (p ^ 3 / 6) t' ∪ Set.Ioo t'' (1 / 6),
      ∀ f : Graphon, t ≤ TGraphon f →
        IpFun p (fun _ => (6 * t) ^ ((1 : ℝ) / 3)) ≤ IpGraphon p f) ∧
    (∃ S : Set ℝ, S.Nonempty ∧ S ⊆ Set.Ioo t' t'' ∧
      ∀ t ∈ S, ∀ f : Graphon, t ≤ TGraphon f →
        (∀ g : Graphon, t ≤ TGraphon g → IpGraphon p f ≤ IpGraphon p g) →
        ¬ (∀ z, f.1 z = (6 * t) ^ ((1 : ℝ) / 3)))

end Audit.A2945s5
