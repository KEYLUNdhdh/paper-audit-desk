import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s40

def IsFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
    ∀ m : ℕ,
      Filter.Tendsto
        (fun N =>
          ((((Φ N).image (fun x => x + m) \ Φ N) ∪
            (Φ N \ (Φ N).image (fun x => x + m))).card : ℝ) /
              ((Φ N).card : ℝ))
        Filter.atTop
        (nhds 0)

def IsTrigPoly (a : ℕ → ℂ) : Prop :=
  ∃ J : ℕ, ∃ c : Fin J → ℂ, ∃ θ : Fin J → ℝ,
    (∀ j, 0 ≤ θ j ∧ θ j < 1) ∧
      ∀ n : ℕ,
        a n =
          ∑ j : Fin J,
            c j * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(θ j) * ↑n)

noncomputable def ultraShift (p : Ultrafilter ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun n => Filter.lim ((↑p : Filter ℕ).map (fun m => f (n + m)))

noncomputable def besSeminorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  (Filter.limsup
    (fun N => (1 / ((Φ N).card : ℝ)) * ∑ n ∈ Φ N, ‖f n‖ ^ 2)
    Filter.atTop) ^ (1 / 2 : ℝ)

def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ), IsFolnerSeq Φ →
    ∀ (a : ℕ → ℂ), IsTrigPoly a →
      ∀ (p : Ultrafilter ℕ),
        IsTrigPoly (ultraShift p a) ∧
          besSeminorm Φ (ultraShift p a) = besSeminorm Φ a

end Audit.A3307s40
