import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2945s1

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

noncomputable def claim_1 : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    ∀ (Wt : Type) [MetricSpace Wt] (τ : Graphon → Wt),
      Function.Surjective τ →
      (∀ f g : Graphon, τ f = τ g ↔
        ∃ σ : unitInterval → unitInterval, Function.Bijective σ ∧
          MeasureTheory.MeasurePreserving σ volume volume ∧
          ∀ x y, f.1 (x, y) = g.1 (σ x, σ y)) →
      ∃ IpT : Wt → ℝ, (∀ f : Graphon, IpT (τ f) = IpGraphon p f) ∧
        LowerSemicontinuous IpT

end Audit.A2945s1
