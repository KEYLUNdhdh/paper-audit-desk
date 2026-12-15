import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s67

def FolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
    ∀ m : ℕ,
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.image (· + m) (Φ N) \ Φ N) ∪
              (Φ N \ Finset.image (· + m) (Φ N))).card : ℝ) /
            ((Φ N).card : ℝ))
        Filter.atTop
        (nhds 0)

noncomputable def upperDensityAlong (Φ : ℕ → Finset ℕ) (A : Set ℕ) : ℝ :=
  Filter.limsup
    (fun N : ℕ =>
      ((↑(Φ N) ∩ A).ncard : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop

def EssentialUltrafilter (Φ : ℕ → Finset ℕ) (p : Ultrafilter ℕ) : Prop :=
  ∀ E : Set ℕ, E ∈ p → 0 < upperDensityAlong Φ E

def claim_1 : Prop :=
  ∀ (Ψ : ℕ → Finset ℕ) (p : Ultrafilter ℕ),
    FolnerSeq Ψ →
    ((∀ E : Set ℕ, E ∈ p → 0 < upperDensityAlong Ψ E) ↔
      EssentialUltrafilter Ψ p)

end Audit.A3307s67
