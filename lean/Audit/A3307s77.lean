import Mathlib

set_option autoImplicit false

namespace Audit.A3307s77

def IsFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, Φ N ≠ ∅) ∧
  ∀ m : ℕ,
    Filter.Tendsto
      (fun N : ℕ =>
        ((((Φ N).image (fun x : ℕ => x + m) \ Φ N) ∪
          (Φ N \ (Φ N).image (fun x : ℕ => x + m))).card : ℝ) /
          ((Φ N).card : ℝ))
      Filter.atTop
      (nhds 0)

def InL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ B : ℝ,
    ∀ N : ℕ,
      (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ) ≤ B

noncomputable def InnerSeq (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  (((Φ N).card : ℂ)⁻¹) *
    (∑ n ∈ Φ N, f n * (starRingEnd ℂ) (h n))

def InnerLimExists (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  ∃ L : ℂ,
    Filter.Tendsto (InnerSeq Φ f h) Filter.atTop (nhds L)

def claim_1 : Prop :=
  ∃ Φ : ℕ → Finset ℕ,
    IsFolnerSeq Φ ∧
    ∃ f h : ℕ → ℂ,
      InL2 Φ f ∧ InL2 Φ h ∧ ¬ InnerLimExists Φ f h

end Audit.A3307s77
