import Mathlib

set_option autoImplicit false

namespace Audit.A3307s59

noncomputable def besNorm (Phi : Nat → Finset Nat) (f : Nat → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => ((Phi N).card : ℝ)⁻¹ * ∑ n ∈ Phi N, ‖f n‖ ^ 2) Filter.atTop)
def folnerSeq (Phi : Nat → Finset Nat) : Prop :=
  (∀ N, (Phi N).Nonempty) ∧ ∀ m : Nat, Filter.Tendsto (fun N => (((Phi N).image (fun n => n + m) \ Phi N).card + (Phi N \ (Phi N).image (fun n => n + m)).card : ℝ) / ((Phi N).card : ℝ)) Filter.atTop (nhds 0)
def seminormFinite (Phi : Nat → Finset Nat) (f : Nat → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N, ((Phi N).card : ℝ)⁻¹ * ∑ n ∈ Phi N, ‖f n‖ ^ 2 ≤ C
def bilinExists (Phi : Nat → Finset Nat) (f h : Nat → ℂ) : Prop :=
  ∃ c : ℂ, Filter.Tendsto (fun N => ((Phi N).card : ℂ)⁻¹ * ∑ n ∈ Phi N, f n * star (h n)) Filter.atTop (nhds c)
def claim_1 : Prop :=
  ∀ (Phi : Nat → Finset Nat) (f h : Nat → ℂ), folnerSeq Phi →
    (∃ c : ℂ, Filter.Tendsto (fun N => ((Phi N).card : ℂ)⁻¹ * ∑ n ∈ Phi N, f n * star (h n)) Filter.atTop (nhds c)) →
    seminormFinite Phi f → seminormFinite Phi h →
    ∀ c : ℂ, Filter.Tendsto (fun N => ((Phi N).card : ℂ)⁻¹ * ∑ n ∈ Phi N, f n * star (h n)) Filter.atTop (nhds c) →
      ‖c‖ ≤ besNorm Phi f * besNorm Phi h

end Audit.A3307s59
