import Mathlib

set_option autoImplicit false

namespace Audit.A3307s78

open Classical Filter
open scoped Topology
noncomputable def besSemiNat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, ‖f n‖ ^ 2) Filter.atTop)
def folnerNat (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m, Tendsto (fun N => ((((Φ N).image (fun x => x + m)) \ (Φ N)) ∪ ((Φ N) \ ((Φ N).image (fun x => x + m)))).card / (Φ N).card) atTop (𝓝 0)
def lp2Nat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N, ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, ‖f n‖ ^ 2 ≤ C
def cauchyNat (Φ : ℕ → Finset ℕ) (seq : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
    besSemiNat Φ (fun n => seq k n - seq j n) ≤ ε
def claim_1 : Prop :=
  ¬ ∀ (Φ : ℕ → Finset ℕ), folnerNat Φ → ∀ seq : ℕ → ℕ → ℂ,
    (∀ j, lp2Nat Φ (seq j)) → cauchyNat Φ seq →
    ∃ f : ℕ → ℂ, lp2Nat Φ f ∧ Tendsto (fun j => besSemiNat Φ (fun n => f n - seq j n)) atTop (𝓝 0)

end Audit.A3307s78
