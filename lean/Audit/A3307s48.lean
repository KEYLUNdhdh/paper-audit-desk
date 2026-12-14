import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s48

universe u

noncomputable def besicovitchAvg {G : Type u} (Φ : ℕ → Finset G) (f : G → ℂ) (N : ℕ) : ℝ :=
  (∑ g ∈ Φ N, ‖f g‖ ^ 2) / ((Φ N).card : ℝ)

noncomputable def besicovitchSeminorm {G : Type u} (Φ : ℕ → Finset G) (f : G → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (besicovitchAvg Φ f) Filter.atTop)

def memBesicovitchL2 {G : Type u} (Φ : ℕ → Finset G) (f : G → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, besicovitchAvg Φ f N ≤ C

def rightShift {G : Type u} [Group G] (g : G) (f : G → ℂ) : G → ℂ :=
  fun h => f (h * g)

open Classical in
noncomputable def finsetSymmDiff {α : Type u} (s t : Finset α) : Finset α :=
  (s \ t) ∪ (t \ s)

open Classical in
noncomputable def TwoSidedFolner {G : Type u} [Group G] (Φ : ℕ → Finset G) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
  ∀ g : G,
    Filter.Tendsto
      (fun N : ℕ =>
        ((finsetSymmDiff ((Φ N).image (fun x => x * g)) (Φ N)).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun N : ℕ =>
        ((finsetSymmDiff (Φ N) ((Φ N).image (fun x => g * x))).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 0)

def CompactAlong {G : Type u} [Group G] (Φ : ℕ → Finset G) (f : G → ℂ) : Prop :=
  ∀ ε > 0, ∃ F : Finset G, ∀ g : G, ∃ h ∈ F,
    besicovitchSeminorm Φ (fun x => rightShift g f x - rightShift h f x) < ε

def IsBohrZeroSet {G : Type u} [Group G] (B : Set G) : Prop :=
  ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : CompactSpace K)
    (_ : T2Space K) (_ : IsTopologicalGroup K) (_ : MeasurableSpace K) (_ : BorelSpace K)
    (a : G →* K) (U : Set K) (μ : MeasureTheory.Measure K),
    IsOpen U ∧ U.Nonempty ∧ (1 : K) ∈ U ∧
    MeasureTheory.Measure.IsHaarMeasure μ ∧ μ (frontier U) = 0 ∧
    B = (a : G → K) ⁻¹' U

def claim_1 : Prop :=
  ∀ (G : Type u) (_ : Group G) (_ : Countable G) (Φ : ℕ → Finset G),
    TwoSidedFolner Φ →
    ∀ f : G → ℂ, memBesicovitchL2 Φ f → CompactAlong Φ f →
    ∀ ε > 0, ∃ B : Set G, IsBohrZeroSet B ∧
      B ⊆ {g : G | besicovitchSeminorm Φ (fun x => rightShift g f x - f x) < ε}

end Audit.A3307s48
