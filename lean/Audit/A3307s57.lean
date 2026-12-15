import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s57

noncomputable def IsFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N => ((((Φ N).image (fun n => n + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun n => n + m))).card : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds 0)

noncomputable def besTerm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (1 / ((Φ N).card : ℝ)) * ∑ n ∈ Φ N, ‖f n‖ ^ 2

noncomputable def besSeminorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  (Filter.limsup (besTerm Φ f) Filter.atTop) ^ ((1 : ℝ) / 2)

def BesFinite (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ N, besTerm Φ f N ≤ B

def claim_1 : Prop :=
  ∀ Φ : ℕ → Finset ℕ,
    IsFolnerSeq Φ →
    ∀ f h : ℕ → ℂ,
      (∀ N,
        (∑ n ∈ Φ N, ‖f n + h n‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (∑ n ∈ Φ N, ‖f n‖ ^ 2) ^ ((1 : ℝ) / 2) +
          (∑ n ∈ Φ N, ‖h n‖ ^ 2) ^ ((1 : ℝ) / 2)) ∧
      (BesFinite Φ f → BesFinite Φ h →
        besSeminorm Φ (fun n => f n + h n) ≤
          besSeminorm Φ f + besSeminorm Φ h) ∧
      (∀ g : ℕ → ℂ, 0 ≤ besSeminorm Φ g) ∧
      (∀ (a : ℂ) (g : ℕ → ℂ), BesFinite Φ g →
        besSeminorm Φ (fun n => a * g n) = ‖a‖ * besSeminorm Φ g)

end Audit.A3307s57
