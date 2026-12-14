import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s40

noncomputable def ultraShift (p : Ultrafilter ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  Filter.limUnder (↑p) (fun m => f (n + m))

def FolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ,
    Filter.Tendsto
      (fun N =>
        ((symmDiff ((Φ N).image (fun x => x + m)) (Φ N)).card : ℝ) /
          ((Φ N).card : ℝ))
      Filter.atTop (nhds 0)

def TrigPoly (a : ℕ → ℂ) : Prop :=
  ∃ (J : ℕ) (c : Fin J → ℂ) (θ : Fin J → ℝ),
    (∀ j, 0 ≤ θ j ∧ θ j < 1) ∧
    ∀ n : ℕ,
      a n = ∑ j : Fin J,
        c j * Complex.exp (2 * Real.pi * Complex.I * (θ j : ℂ) * (n : ℂ))

noncomputable def besNorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt
    (Filter.limsup
      (fun N =>
        (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ))
      Filter.atTop)

def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ) (a : ℕ → ℂ) (p : Ultrafilter ℕ),
    FolnerSeq Φ →
    TrigPoly a →
    TrigPoly (ultraShift p a) ∧ besNorm Φ (ultraShift p a) = besNorm Φ a

end Audit.A3307s40
