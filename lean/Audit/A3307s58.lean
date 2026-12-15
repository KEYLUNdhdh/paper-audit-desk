import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s58

noncomputable def AvgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (1 / (Φ N).card) * ∑ n ∈ Φ N, ‖f n‖ ^ 2
noncomputable def BesNorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (AvgSq Φ f) Filter.atTop)
def IsFolner (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m : ℕ, Filter.Tendsto (fun N => (((Φ N).image (fun x => x + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun x => x + m))).card / (Φ N).card) Filter.atTop (nhds 0)
def EventuallyAgrees (Ψ Φ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᶠ N in Filter.atTop, Ψ N = Φ (σ N)
def claim_1 : Prop :=
  ∀ (Φ Ψ : ℕ → Finset ℕ) (f : ℕ → ℂ), IsFolner Φ → EventuallyAgrees Ψ Φ → BesNorm Ψ f ≤ BesNorm Φ f

end Audit.A3307s58
