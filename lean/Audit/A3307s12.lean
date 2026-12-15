import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s12

noncomputable def avgSq1 (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  ((Phi N).card : ℝ)⁻¹ * ∑ n ∈ Phi N, ‖f n‖ ^ 2
noncomputable def besNormSq1 (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Filter.limsup (fun N => avgSq1 Phi f N) Filter.atTop
noncomputable def besNorm1 (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (besNormSq1 Phi f)
def IsFolner1 (Phi : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Phi N).Nonempty) ∧ ∀ m : ℕ, Filter.Tendsto (fun N => ((((Phi N).image (fun x => x + m) \ Phi N) ∪ (Phi N \ (Phi N).image (fun x => x + m))).card : ℝ) / ((Phi N).card : ℝ)) Filter.atTop (nhds 0)
def InL21 (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, avgSq1 Phi f N ≤ C
def Cauchy1 (Phi : ℕ → Finset ℕ) (seq : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ j : ℕ, ∀ k : ℕ, N0 ≤ j → N0 ≤ k → besNorm1 Phi (fun n => seq k n - seq j n) ≤ ε
def claim_1 : Prop :=
  ∀ Phi : ℕ → Finset ℕ, IsFolner1 Phi → (∀ N : ℕ, Phi N ⊆ Phi (N + 1)) → ∀ seq : ℕ → ℕ → ℂ, (∀ j : ℕ, InL21 Phi (seq j)) → Cauchy1 Phi seq → ∃ f : ℕ → ℂ, InL21 Phi f ∧ Filter.Tendsto (fun j => besNorm1 Phi (fun n => f n - seq j n)) Filter.atTop (nhds 0)

end Audit.A3307s12
