import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s78

noncomputable def avgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, ‖f n‖ ^ 2

noncomputable def besSeminorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => avgSq Φ f N) Filter.atTop)

def IsFolner (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N : ℕ =>
      ((((Φ N).image (fun x : ℕ => x + m) \ Φ N) ∪
        (Φ N \ (Φ N).image (fun x : ℕ => x + m))).card : ℝ) /
        ((Φ N).card : ℝ))
    Filter.atTop (nhds (0 : ℝ))

def IsL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N, avgSq Φ f N ≤ C

def CauchyBes (Φ : ℕ → Finset ℕ) (u : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ∀ k : ℕ, N ≤ k →
    besSeminorm Φ (u k - u j) ≤ ε

def claim_1 : Prop :=
  ∃ Φ : ℕ → Finset ℕ, IsFolner Φ ∧
    ∃ u : ℕ → ℕ → ℂ, (∀ j, IsL2 Φ (u j)) ∧ CauchyBes Φ u ∧
      ¬ ∃ f : ℕ → ℂ, IsL2 Φ f ∧
        Filter.Tendsto (fun j => besSeminorm Φ (f - u j)) Filter.atTop (nhds (0 : ℝ))

end Audit.A3307s78
