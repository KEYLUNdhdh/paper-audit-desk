import Mathlib

set_option autoImplicit false

namespace Audit.A3307s11

noncomputable def IsFolner1 (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m : ℕ, Filter.Tendsto (fun N => (((Φ N).image (fun x => x + m) \ Φ N ∪ (Φ N \ (Φ N).image (fun x => x + m))).card : ℝ) / ((Φ N).card : ℝ)) Filter.atTop (nhds 0)
noncomputable def AvgSq1 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)
noncomputable def BesNorm1 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (AvgSq1 Φ f) Filter.atTop)
noncomputable def InL2_1 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ N, AvgSq1 Φ f N ≤ B
noncomputable def Cauchy1 (Φ : ℕ → Finset ℕ) (f : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, ∀ j k : ℕ, j ≥ N₀ → k ≥ N₀ → BesNorm1 Φ (fun n => f k n - f j n) ≤ ε
noncomputable def IsSubseq1 (Φ Ψ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ Ψ = fun N => Φ (σ N)
noncomputable def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ), IsFolner1 Φ → ∀ (f : ℕ → ℕ → ℂ),
    (∀ j, InL2_1 Φ (f j)) → Cauchy1 Φ f →
    ∃ (Ψ : ℕ → Finset ℕ), IsSubseq1 Φ Ψ ∧ IsFolner1 Ψ ∧ ∃ g : ℕ → ℂ,
      InL2_1 Ψ g ∧ Filter.Tendsto (fun j => BesNorm1 Ψ (fun n => g n - f j n)) Filter.atTop (nhds 0) ∧
      ∀ a b : ℝ, (∀ j n, a ≤ Complex.re (f j n) ∧ Complex.re (f j n) ≤ b ∧ Complex.im (f j n) = 0) →
        ∀ n, a ≤ Complex.re (g n) ∧ Complex.re (g n) ≤ b ∧ Complex.im (g n) = 0

end Audit.A3307s11
