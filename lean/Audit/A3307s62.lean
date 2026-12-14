import Mathlib

set_option autoImplicit false

namespace Audit.A3307s62

noncomputable def besNorm (Phi : Nat → Finset Nat) (f : Nat → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => ((Phi N).card : ℝ)⁻¹ * ∑ n ∈ Phi N, ‖f n‖ ^ 2) Filter.atTop)
def folnerSeq (Phi : Nat → Finset Nat) : Prop :=
  (∀ N, (Phi N).Nonempty) ∧ ∀ m : Nat, Filter.Tendsto (fun N => (((Phi N).image (fun n => n + m) \ Phi N).card + (Phi N \ (Phi N).image (fun n => n + m)).card : ℝ) / ((Phi N).card : ℝ)) Filter.atTop (nhds 0)
def seminormFinite (Phi : Nat → Finset Nat) (f : Nat → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N, ((Phi N).card : ℝ)⁻¹ * ∑ n ∈ Phi N, ‖f n‖ ^ 2 ≤ C
def trigPoly (a : Nat → ℂ) : Prop :=
  ∃ (J : Nat) (c : Nat → ℂ) (theta : Nat → ℝ), (∀ j, j < J → 0 ≤ theta j ∧ theta j < 1) ∧
    ∀ n, a n = ∑ j ∈ Finset.range J, c j * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (theta j : ℂ))
def besicovitch (Phi : Nat → Finset Nat) (f : Nat → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Nat → ℂ, trigPoly a ∧ besNorm Phi (fun n => f n - a n) < ε
def besPerp (Phi : Nat → Finset Nat) (h : Nat → ℂ) : Prop :=
  seminormFinite Phi h ∧ ∀ theta : ℝ, 0 ≤ theta → theta < 1 →
    Filter.Tendsto (fun N => ((Phi N).card : ℂ)⁻¹ * ∑ n ∈ Phi N, h n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (theta : ℂ))) Filter.atTop (nhds 0)
def claim_1 : Prop :=
  ∀ (Phi : Nat → Finset Nat) (f h : Nat → ℂ), folnerSeq Phi → besicovitch Phi f → besPerp Phi h →
    (∃ c : ℂ, Filter.Tendsto (fun N => ((Phi N).card : ℂ)⁻¹ * ∑ n ∈ Phi N, f n * star (h n)) Filter.atTop (nhds c)) ∧
    ∀ c : ℂ, Filter.Tendsto (fun N => ((Phi N).card : ℂ)⁻¹ * ∑ n ∈ Phi N, f n * star (h n)) Filter.atTop (nhds c) → c = 0

end Audit.A3307s62
