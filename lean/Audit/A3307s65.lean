import Mathlib

set_option autoImplicit false

namespace Audit.A3307s65

open Classical Filter
open scoped Topology
noncomputable def besSemiNat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, ‖f n‖ ^ 2) Filter.atTop)
def folnerNat (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m, Tendsto (fun N => ((((Φ N).image (fun x => x + m)) \ (Φ N)) ∪ ((Φ N) \ ((Φ N).image (fun x => x + m)))).card / (Φ N).card) atTop (𝓝 0)
def lp2Nat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N, ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, ‖f n‖ ^ 2 ≤ C
def shiftNat (m : ℕ) (f : ℕ → ℂ) : ℕ → ℂ := fun n => f (n + m)
def compactNat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧
    besSemiNat Φ (fun n => shiftNat m f n - shiftNat k f n) < ε
def trigPolyNat (a : ℕ → ℂ) : Prop :=
  ∃ (J : ℕ) (c : Fin J → ℂ) (θ : Fin J → ℝ), (∀ j, 0 ≤ θ j ∧ θ j < 1) ∧
    ∀ n, a n = ∑ j, c j * Complex.exp (2 * Real.pi * Complex.I * (θ j) * n)
def besicAPNat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℕ → ℂ, trigPolyNat a ∧ besSemiNat Φ (fun n => f n - a n) < ε
def claim_1 : Prop :=
  (∀ (Φ : ℕ → Finset ℕ), folnerNat Φ → ∀ a : ℕ → ℂ, trigPolyNat a → compactNat Φ a) ∧
  (∀ (Φ : ℕ → Finset ℕ), folnerNat Φ → ∀ f : ℕ → ℂ, besicAPNat Φ f → compactNat Φ f) ∧
  (∀ (Φ : ℕ → Finset ℕ), folnerNat Φ →
    IsClosed {f : ℕ → ℂ | lp2Nat Φ f ∧ compactNat Φ f} ∧
    ∀ f g : ℕ → ℂ, lp2Nat Φ f → lp2Nat Φ g → compactNat Φ f → compactNat Φ g →
      ∀ c d : ℂ, compactNat Φ (fun n => c * f n + d * g n))

end Audit.A3307s65
