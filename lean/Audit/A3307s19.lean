import Mathlib

set_option autoImplicit false

namespace Audit.A3307s19

noncomputable def IsFolner5 (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m : ℕ, Filter.Tendsto (fun N => (((Φ N).image (fun x => x + m) \ Φ N ∪ (Φ N \ (Φ N).image (fun x => x + m))).card : ℝ) / ((Φ N).card : ℝ)) Filter.atTop (nhds 0)
noncomputable def AvgSq5 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)
noncomputable def BesNorm5 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (AvgSq5 Φ f) Filter.atTop)
noncomputable def InL2_5 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ N, AvgSq5 Φ f N ≤ B
noncomputable def InnerAvg5 (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Φ N, f n * star (h n)) / ((Φ N).card : ℂ)
noncomputable def InnerExists5 (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  ∃ c : ℂ, Filter.Tendsto (InnerAvg5 Φ f h) Filter.atTop (nhds c)
noncomputable def innerVal5 (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : ℂ := by
  classical
  exact if hc : ∃ c : ℂ, Filter.Tendsto (InnerAvg5 Φ f h) Filter.atTop (nhds c) then Classical.choose hc else 0
noncomputable def IsSubseq5 (Φ Ψ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ Ψ = fun N => Φ (σ N)
noncomputable def Perp5 (U : (ℕ → Finset ℕ) → Set (ℕ → ℂ)) (Ψ : ℕ → Finset ℕ) (v : ℕ → ℂ) : Prop :=
  InL2_5 Ψ v ∧ ∀ u ∈ U Ψ, InnerExists5 Ψ u v ∧ innerVal5 Ψ u v = 0
noncomputable def claim_1 : Prop :=
  ∀ (U : (ℕ → Finset ℕ) → Set (ℕ → ℂ)) (Φ Ψ : ℕ → Finset ℕ) (f fU : ℕ → ℂ),
    IsFolner5 Φ → IsSubseq5 Φ Ψ → IsFolner5 Ψ →
    fU ∈ U Ψ → Perp5 U Ψ (fun n => f n - fU n) →
    (∀ g ∈ U Ψ, BesNorm5 Ψ (fun n => f n - fU n) ≤ BesNorm5 Ψ (fun n => f n - g n)) →
    (∀ fU' : ℕ → ℂ, fU' ∈ U Ψ → Perp5 U Ψ (fun n => f n - fU' n) →
      BesNorm5 Ψ (fun n => fU n - fU' n) = 0) ∧
    (∀ fU' : ℕ → ℂ, fU' ∈ U Ψ →
      BesNorm5 Ψ (fun n => f n - fU' n) = ⨅ g ∈ U Ψ, BesNorm5 Ψ (fun n => f n - g n) →
      BesNorm5 Ψ (fun n => fU n - fU' n) = 0)

end Audit.A3307s19
