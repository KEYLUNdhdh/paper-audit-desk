import Mathlib

set_option autoImplicit false

namespace Audit.A3307s13

noncomputable def IsFolner3 (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m : ℕ, Filter.Tendsto (fun N => (((Φ N).image (fun x => x + m) \ Φ N ∪ (Φ N \ (Φ N).image (fun x => x + m))).card : ℝ) / ((Φ N).card : ℝ)) Filter.atTop (nhds 0)
noncomputable def AvgSq3 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)
noncomputable def BesNorm3 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (AvgSq3 Φ f) Filter.atTop)
noncomputable def InL2_3 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ N, AvgSq3 Φ f N ≤ B
noncomputable def InnerAvg3 (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Φ N, f n * star (h n)) / ((Φ N).card : ℂ)
noncomputable def InnerExists3 (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  ∃ c : ℂ, Filter.Tendsto (InnerAvg3 Φ f h) Filter.atTop (nhds c)
noncomputable def innerVal3 (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : ℂ := by
  classical
  exact if hc : ∃ c : ℂ, Filter.Tendsto (InnerAvg3 Φ f h) Filter.atTop (nhds c) then Classical.choose hc else 0
noncomputable def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ), IsFolner3 Φ → ∀ (u_seq : ℕ → ℕ → ℂ) (u : ℕ → ℂ),
    (∀ j, InL2_3 Φ (u_seq j)) → InL2_3 Φ u →
    (∀ j, BesNorm3 Φ (u_seq j) = 1) →
    (∀ j k, j ≠ k → InnerExists3 Φ (u_seq j) (u_seq k) ∧ innerVal3 Φ (u_seq j) (u_seq k) = 0) →
    (∀ j, InnerExists3 Φ u (u_seq j)) →
    (∑' j : ℕ, ‖innerVal3 Φ u (u_seq (j + 1))‖ ^ 2) ≤ BesNorm3 Φ u ^ 2

end Audit.A3307s13
