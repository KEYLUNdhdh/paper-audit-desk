import Mathlib

set_option autoImplicit false

namespace Audit.A3307s61

def folnerSeq (Phi : Nat → Finset Nat) : Prop :=
  (∀ N, (Phi N).Nonempty) ∧ ∀ m : Nat, Filter.Tendsto (fun N => (((Phi N).image (fun n => n + m) \ Phi N).card + (Phi N \ (Phi N).image (fun n => n + m)).card : ℝ) / ((Phi N).card : ℝ)) Filter.atTop (nhds 0)
def seminormFinite (Phi : Nat → Finset Nat) (f : Nat → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N, ((Phi N).card : ℝ)⁻¹ * ∑ n ∈ Phi N, ‖f n‖ ^ 2 ≤ C
def bilinExists (Phi : Nat → Finset Nat) (f h : Nat → ℂ) : Prop :=
  ∃ c : ℂ, Filter.Tendsto (fun N => ((Phi N).card : ℂ)⁻¹ * ∑ n ∈ Phi N, f n * star (h n)) Filter.atTop (nhds c)
def isSubseq (Psi Phi : Nat → Finset Nat) : Prop :=
  ∃ sigma : Nat → Nat, StrictMono sigma ∧ ∀ N, Psi N = Phi (sigma N)
def claim_1 : Prop :=
  ∀ (Phi : Nat → Finset Nat) (f h : Nat → ℂ), folnerSeq Phi →
    seminormFinite Phi f → seminormFinite Phi h →
    ∃ Psi : Nat → Finset Nat, isSubseq Psi Phi ∧ folnerSeq Psi ∧ bilinExists Psi f h

end Audit.A3307s61
