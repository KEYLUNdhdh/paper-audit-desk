import Mathlib

set_option autoImplicit false

namespace Audit.A3307s12

noncomputable def IsFolner2 (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m : ℕ, Filter.Tendsto (fun N => (((Φ N).image (fun x => x + m) \ Φ N ∪ (Φ N \ (Φ N).image (fun x => x + m))).card : ℝ) / ((Φ N).card : ℝ)) Filter.atTop (nhds 0)
noncomputable def AvgSq2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)
noncomputable def BesNorm2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (AvgSq2 Φ f) Filter.atTop)
noncomputable def InL2_2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ N, AvgSq2 Φ f N ≤ B
noncomputable def Cauchy2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, ∀ j k : ℕ, j ≥ N₀ → k ≥ N₀ → BesNorm2 Φ (fun n => f k n - f j n) ≤ ε
noncomputable def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ), IsFolner2 Φ → (∀ N, Φ N ⊆ Φ (N + 1)) →
    ∀ (f : ℕ → ℕ → ℂ), (∀ j, InL2_2 Φ (f j)) → Cauchy2 Φ f →
    ∃ g : ℕ → ℂ, InL2_2 Φ g ∧
      Filter.Tendsto (fun j => BesNorm2 Φ (fun n => g n - f j n)) Filter.atTop (nhds 0)

end Audit.A3307s12
