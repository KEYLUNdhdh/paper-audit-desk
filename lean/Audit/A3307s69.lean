import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s69

def diffFinset (a b : Finset ℕ) : Finset ℤ :=
  (a ×ˢ b).image fun p => (p.1 : ℤ) - (p.2 : ℤ)

def symmDiffCard (Φ : ℕ → Finset ℕ) (m N : ℕ) : ℝ :=
  ((((Φ N).image fun x => x + m) \ (Φ N)) ∪ ((Φ N) \ ((Φ N).image fun x => x + m))).card

def isTempered (Φ : ℕ → Finset ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    (((Finset.Icc 1 N).biUnion fun k => diffFinset (Φ (N + 1)) (Φ k)).card : ℝ)
      ≤ C * ((Φ (N + 1)).card : ℝ)

def isFolner (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
    ∀ m : ℕ, Filter.Tendsto
      (fun N : ℕ => symmDiffCard Φ m N / ((Φ N).card : ℝ))
      Filter.atTop (nhds 0)

def claim_1 : Prop :=
  ∀ Φ : ℕ → Finset ℕ, isFolner Φ →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ isTempered (fun N => Φ (σ N))

end Audit.A3307s69
