import Mathlib

set_option autoImplicit false

namespace Audit.A3069s6

open Filter Topology Set

def CoverFunctionExists (X : Type) (m : PseudoMetricSpace X) (ε : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ U : Fin n → Set X, (∀ i, @IsOpen X m.toUniformSpace.toTopologicalSpace (U i)) ∧ (∀ i, @Metric.diam X m (U i) < ε) ∧ (⋃ i, U i) = univ

noncomputable def covNum (X : Type) (m : PseudoMetricSpace X) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ n, CoverFunctionExists X m ε n then Nat.find h else 0

def HasTameGrowthOfCoveringNumbers (X : Type) (m : PseudoMetricSpace X) : Prop :=
  ∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun ε : ℝ => ε ^ δ * Real.log (covNum X m ε : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds 0)

def claim_1 : Prop :=
  (∀ (X : Type) (m0 : PseudoMetricSpace X) (hc0 : @CompactSpace X m0.toUniformSpace.toTopologicalSpace),
    (∀ x y : X, @dist X m0.toDist x y = 0 → x = y) →
    ∃ (m : PseudoMetricSpace X) (hc : @CompactSpace X m.toUniformSpace.toTopologicalSpace),
      (∀ x y : X, @dist X m.toDist x y ≤ @dist X m0.toDist x y) ∧
      (∀ x y : X, @dist X m.toDist x y = 0 → x = y) ∧
      HasTameGrowthOfCoveringNumbers X m) ∧
  (∀ (Y : Type) (t : TopologicalSpace Y) (c : @CompactSpace Y t),
    @TopologicalSpace.MetrizableSpace Y t →
    ∃ (m : PseudoMetricSpace Y) (hc : @CompactSpace Y m.toUniformSpace.toTopologicalSpace),
      m.toUniformSpace.toTopologicalSpace = t ∧
      (∀ x y : Y, @dist Y m.toDist x y = 0 → x = y) ∧
      HasTameGrowthOfCoveringNumbers Y m)

end Audit.A3069s6
