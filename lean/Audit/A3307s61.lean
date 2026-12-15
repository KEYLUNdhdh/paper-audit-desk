import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s61

noncomputable def AvgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (1 / (Φ N).card) * ∑ n ∈ Φ N, ‖f n‖ ^ 2
noncomputable def InnerAvg (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  (1 / ((Φ N).card : ℂ)) * ∑ n ∈ Φ N, f n * star (h n)
def InnerExists (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  ∃ c : ℂ, Filter.Tendsto (InnerAvg Φ f h) Filter.atTop (nhds c)
def BesFinite (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  BddAbove (Set.range (AvgSq Φ f))
def IsFolner (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m : ℕ, Filter.Tendsto (fun N => (((Φ N).image (fun x => x + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun x => x + m))).card / (Φ N).card) Filter.atTop (nhds 0)
def IsSubsequence (Ψ Φ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ N, Ψ N = Φ (σ N)
def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ), IsFolner Φ → BesFinite Φ f → BesFinite Φ h → ∃ Ψ : ℕ → Finset ℕ, IsSubsequence Ψ Φ ∧ InnerExists Ψ f h

end Audit.A3307s61
