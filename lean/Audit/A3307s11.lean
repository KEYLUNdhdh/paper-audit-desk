import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s11

noncomputable def FolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
    ∀ m, Filter.Tendsto
      (fun N =>
        ((((Φ N).image (fun x => x + m) \ Φ N) ∪
          (Φ N \ (Φ N).image (fun x => x + m))).card : ℝ) /
          ((Φ N).card : ℝ))
      Filter.atTop (nhds 0)

noncomputable def besRatio (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)

noncomputable def besNorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => besRatio Φ f N) Filter.atTop)

def InL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ M : ℝ, ∀ N, besRatio Φ f N ≤ M

def CauchyBes (Φ : ℕ → Finset ℕ) (fseq : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N,
    besNorm Φ (fun n => fseq k n - fseq j n) ≤ ε

def IsSubsequenceOf (Ψ Φ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ N, Ψ N = Φ (σ N)

def claim_1 : Prop :=
  ∀ Φ : ℕ → Finset ℕ,
    FolnerSeq Φ →
    ∀ fseq : ℕ → ℕ → ℂ,
      (∀ j, InL2 Φ (fseq j)) →
      CauchyBes Φ fseq →
      ∃ Ψ : ℕ → Finset ℕ,
        IsSubsequenceOf Ψ Φ ∧
        ∃ f : ℕ → ℂ,
          InL2 Ψ f ∧
          Filter.Tendsto
            (fun j => besNorm Ψ (fun n => f n - fseq j n))
            Filter.atTop (nhds 0) ∧
          ∀ a b : ℝ,
            (∀ j n, (fseq j n).im = 0 ∧ a ≤ (fseq j n).re ∧ (fseq j n).re ≤ b) →
            ∀ n, (f n).im = 0 ∧ a ≤ (f n).re ∧ (f n).re ≤ b

end Audit.A3307s11
