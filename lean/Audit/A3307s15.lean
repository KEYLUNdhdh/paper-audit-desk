import Mathlib

set_option autoImplicit false

namespace Audit.A3307s15

noncomputable def IsFolner4 (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m : ℕ, Filter.Tendsto (fun N => (((Φ N).image (fun x => x + m) \ Φ N ∪ (Φ N \ (Φ N).image (fun x => x + m))).card : ℝ) / ((Φ N).card : ℝ)) Filter.atTop (nhds 0)
noncomputable def InnerAvg4 (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Φ N, f n * star (h n)) / ((Φ N).card : ℂ)
noncomputable def InnerExists4 (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  ∃ c : ℂ, Filter.Tendsto (InnerAvg4 Φ f h) Filter.atTop (nhds c)
noncomputable def TrigPoly4 (a : ℕ → ℂ) : Prop :=
  ∃ (J : ℕ) (c : ℕ → ℂ) (θ : ℕ → ℝ),
    (∀ j, j < J → 0 ≤ θ j ∧ θ j < 1) ∧
    ∀ n, a n = ∑ j ∈ Finset.range J, c j * Complex.exp (2 * Real.pi * Complex.I * (θ j : ℂ) * (n : ℂ))
noncomputable def claim_1 : Prop :=
  ∀ (θ : ℝ), θ ∈ Set.Ioo 0 1 → ∀ (Φ : ℕ → Finset ℕ), IsFolner4 Φ →
    Filter.Tendsto (fun N => (∑ n ∈ Φ N, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))) / ((Φ N).card : ℂ)) Filter.atTop (nhds 0) ∧
    ∀ a b : ℕ → ℂ, TrigPoly4 a → TrigPoly4 b → InnerExists4 Φ a b

end Audit.A3307s15
