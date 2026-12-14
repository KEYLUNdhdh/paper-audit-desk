import Mathlib

set_option autoImplicit false

namespace Audit.A3307s23

open Classical Filter
open scoped Topology
noncomputable def besSemiNat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, ‖f n‖ ^ 2) Filter.atTop)
noncomputable def bilinAvgNat (Φ : ℕ → Finset ℕ) (f g : ℕ → ℂ) (N : ℕ) : ℂ :=
  ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N, f n * starRingEnd ℂ (g n)
def bilinExistsNat (Φ : ℕ → Finset ℕ) (f g : ℕ → ℂ) : Prop :=
  ∃ x : ℂ, Tendsto (fun N => bilinAvgNat Φ f g N) atTop (𝓝 x)
noncomputable def bilinNat (Φ : ℕ → Finset ℕ) (f g : ℕ → ℂ) : ℂ :=
  if h : ∃ x : ℂ, Tendsto (fun N => bilinAvgNat Φ f g N) atTop (𝓝 x) then Classical.choose h else 0
def subseqNat (Φ Ψ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ N, Ψ N = Φ (σ N)
def folnerNat (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ m, Tendsto (fun N => ((((Φ N).image (fun x => x + m)) \ (Φ N)) ∪ ((Φ N) \ ((Φ N).image (fun x => x + m)))).card / (Φ N).card) atTop (𝓝 0)
def lp2Nat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N, ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, ‖f n‖ ^ 2 ≤ C
def shiftNat (m : ℕ) (f : ℕ → ℂ) : ℕ → ℂ := fun n => f (n + m)
def compactNat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧
    besSemiNat Φ (fun n => shiftNat m f n - shiftNat k f n) < ε
def weakMixNat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ h : ℕ → ℂ, (∃ B : ℝ, ∀ n, ‖h n‖ ≤ B) → ∀ Ψ : ℕ → Finset ℕ, subseqNat Φ Ψ →
    (∀ n, bilinExistsNat Ψ (shiftNat n f) h) →
    Filter.limsup (fun N => ((Ψ N).filter (fun x => x ∈ {n | ε < ‖bilinNat Ψ (shiftNat n f) h‖})).card / (Ψ N).card) atTop = 0
def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ), folnerNat Φ → ∀ f h : ℕ → ℂ, lp2Nat Φ f → lp2Nat Φ h →
    compactNat Φ f → weakMixNat Φ h → bilinExistsNat Φ f h ∧ bilinNat Φ f h = 0

end Audit.A3307s23
