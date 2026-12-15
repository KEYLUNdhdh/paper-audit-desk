import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s62

noncomputable def AvgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (1 / (Φ N).card) * ∑ n ∈ Φ N, ‖f n‖ ^ 2
noncomputable def BesNorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (AvgSq Φ f) Filter.atTop)
noncomputable def InnerAvg (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  (1 / ((Φ N).card : ℂ)) * ∑ n ∈ Φ N, f n * star (h n)
def BesFinite (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  BddAbove (Set.range (AvgSq Φ f))
def IsFolner (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m : ℕ, Filter.Tendsto (fun N => (((Φ N).image (fun x => x + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun x => x + m))).card / (Φ N).card) Filter.atTop (nhds 0)
noncomputable def ExpTerm (θ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))
def TrigPoly (a : ℕ → ℂ) : Prop :=
  ∃ (J : ℕ) (c : ℕ → ℂ) (θ : ℕ → ℝ), (∀ j, j < J → 0 ≤ θ j ∧ θ j < 1) ∧ ∀ n : ℕ, a n = ∑ j ∈ Finset.range J, c j * ExpTerm (θ j) n
def BesAP (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℕ → ℂ, TrigPoly a ∧ BesNorm Φ (fun n => f n - a n) < ε
noncomputable def OrthAvg (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (θ : ℝ) (N : ℕ) : ℂ :=
  (1 / ((Φ N).card : ℂ)) * ∑ n ∈ Φ N, f n * ExpTerm θ n
def BesOrth (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  BesFinite Φ f ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 → Filter.Tendsto (OrthAvg Φ f θ) Filter.atTop (nhds 0)
def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ), IsFolner Φ → BesAP Φ f → BesOrth Φ h → Filter.Tendsto (InnerAvg Φ f h) Filter.atTop (nhds 0)

end Audit.A3307s62
