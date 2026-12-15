import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s7

noncomputable def densRatio (Φ : ℕ → Finset ℕ) (A : Set ℕ) (N : ℕ) : ℝ :=
  ((A ∩ (Φ N : Set ℕ)).ncard : ℝ) / ((Φ N).card : ℝ)
def IsFolnerNat (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m : ℕ, Filter.Tendsto
    (fun N => (((Φ N).image (fun x => x + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun x => x + m))).card / (Φ N).card)
    Filter.atTop (nhds 0)
def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ) (A : ℕ → Set ℕ), IsFolnerNat Φ →
    (∀ n, ∃ d : ℝ, Filter.Tendsto (densRatio Φ (A n)) Filter.atTop (nhds d)) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ n, ∃ d : ℝ,
      Filter.Tendsto (densRatio Φ (A n)) Filter.atTop (nhds d) ∧ ε ≤ d) →
    ∃ σ : ℕ → ℕ, Function.Injective σ ∧ ∀ n,
      0 < Filter.limsup (densRatio Φ (⋂ i ∈ Finset.Icc 1 n, A (σ i))) Filter.atTop

end Audit.A3307s7
