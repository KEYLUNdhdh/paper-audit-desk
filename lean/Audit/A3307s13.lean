import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s13

noncomputable def avgSq2 (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  ((Phi N).card : ℝ)⁻¹ * ∑ n ∈ Phi N, ‖f n‖ ^ 2
noncomputable def besNormSq2 (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Filter.limsup (fun N => avgSq2 Phi f N) Filter.atTop
noncomputable def besNorm2 (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (besNormSq2 Phi f)
noncomputable def innerAvg2 (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) (g : ℕ → ℂ) (N : ℕ) : ℂ :=
  ((Phi N).card : ℂ)⁻¹ * ∑ n ∈ Phi N, f n * star (g n)
def IsFolner2 (Phi : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Phi N).Nonempty) ∧ ∀ m : ℕ, Filter.Tendsto (fun N => ((((Phi N).image (fun x => x + m) \ Phi N) ∪ (Phi N \ (Phi N).image (fun x => x + m))).card : ℝ) / ((Phi N).card : ℝ)) Filter.atTop (nhds 0)
def InL22 (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, avgSq2 Phi f N ≤ C
def claim_1 : Prop :=
  ∀ Phi : ℕ → Finset ℕ, IsFolner2 Phi → ∀ uSeq : ℕ → ℕ → ℂ, (∀ j : ℕ, InL22 Phi (uSeq j)) → (∀ j : ℕ, besNorm2 Phi (uSeq j) = 1) → (∀ j : ℕ, ∀ k : ℕ, j ≠ k → Filter.Tendsto (fun N => innerAvg2 Phi (uSeq j) (uSeq k) N) Filter.atTop (nhds 0)) → ∀ u : ℕ → ℂ, InL22 Phi u → ∀ c : ℕ → ℂ, (∀ j : ℕ, Filter.Tendsto (fun N => innerAvg2 Phi u (uSeq j) N) Filter.atTop (nhds (c j))) → (∑' j : ℕ, ‖c (j + 1)‖ ^ 2) ≤ besNorm2 Phi u ^ 2

end Audit.A3307s13
