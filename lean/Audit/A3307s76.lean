import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s76

noncomputable def AvgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (1 / (Φ N).card) * ∑ n ∈ Φ N, ‖f n‖ ^ 2
noncomputable def BesNorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (AvgSq Φ f) Filter.atTop)
def BesFinite (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  BddAbove (Set.range (AvgSq Φ f))
def IsFolner (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m : ℕ, Filter.Tendsto (fun N => (((Φ N).image (fun x => x + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun x => x + m))).card / (Φ N).card) Filter.atTop (nhds 0)
def claim_1 : Prop :=
  ∃ (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ), IsFolner Φ ∧ BesFinite Φ f ∧ f ≠ 0 ∧ BesNorm Φ f = 0

end Audit.A3307s76
