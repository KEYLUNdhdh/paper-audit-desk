import Mathlib

set_option autoImplicit false

namespace Audit.A3307s69

/-- A Følner sequence on ℕ: a sequence of finite non-empty subsets of ℕ
    satisfying the asymptotic invariance condition under translations. -/
def IsFølner (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  (∀ m : ℕ, Filter.Tendsto
    (fun N => (((Φ N).image (fun n => n + m) \ Φ N ∪ Φ N \ (Φ N).image (fun n => n + m))
      : Finset ℕ).card / ((Φ N).card : ℝ))
    Filter.atTop (nhds 0))

/-- A subsequence of a sequence of finsets. -/
def IsSubseq (Ψ Φ : ℕ → Finset ℕ) : Prop :=
  ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ N, Ψ N = Φ (j N)

/-- The set of differences {a - b : a ∈ A, b ∈ B} for finsets of naturals. -/
def setOfDiffs (A B : Finset ℕ) : Finset ℤ :=
  (A ×ˢ B).image (fun p => (p.1 : ℤ) - (p.2 : ℤ))

/-- A Følner sequence is tempered if there exists C > 0 such that for every N,
    |⋃_{k=1}^{N} (Φ_{N+1} - Φ_k)| ≤ C · |Φ_{N+1}|. -/
def IsTempered (Φ : ℕ → Finset ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ,
      (((Finset.Icc 1 N).biUnion (fun k => setOfDiffs (Φ (N + 1)) (Φ k))).card : ℝ)
        ≤ C * ((Φ (N + 1)).card : ℝ)

def claim_1 : Prop :=
  ∀ Φ : ℕ → Finset ℕ, IsFølner Φ → ∃ Ψ : ℕ → Finset ℕ, IsSubseq Ψ Φ ∧ IsTempered Ψ

end Audit.A3307s69
