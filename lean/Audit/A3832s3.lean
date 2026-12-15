import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3832s3

noncomputable def prevIdx {N : ℕ} (t : Fin N) : Fin N :=
  ⟨(t.val + N - 1) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le t.val) t.isLt)⟩

noncomputable def fourierCoeff {N : ℕ} (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ t : Fin N, f t * Complex.exp (-(2 * Real.pi * Complex.I) * ((k.val * t.val : ℕ) : ℂ) / (N : ℂ))

noncomputable def tvNorm {N : ℕ} (g : Fin N → ℂ) : ℝ :=
  ∑ t : Fin N, ‖g t - g (prevIdx t)‖

noncomputable def diffSupport {N : ℕ} (f : Fin N → ℂ) : Finset (Fin N) :=
  Finset.univ.filter (fun t => f t ≠ f (prevIdx t))

noncomputable def uniqueTvMinimizer {N : ℕ} (f : Fin N → ℂ) (Ω : Finset (Fin N)) : Prop :=
  ∀ g : Fin N → ℂ, (∀ ω ∈ Ω, fourierCoeff g ω = fourierCoeff f ω) → tvNorm g ≤ tvNorm f → g = f

def claim_1 : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 →
  ∀ M : ℝ,
  ∀ α : ℝ → ℝ,
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ (N : ℕ) (hN : 1 ≤ N)
  (S : Type) [MeasurableSpace S] (μ : MeasureTheory.Measure S) [MeasureTheory.IsProbabilityMeasure μ]
  (Ω : S → Finset (Fin N))
  (hΩ : ∀ A : Finset (Fin N), (μ {s | ∀ k : Fin N, k ∈ Ω s ↔ k ∈ A}).toReal = τ ^ A.card * (1 - τ) ^ (N - A.card))
  (f : Fin N → ℂ),
  ((diffSupport f).card : ℝ) ≤ α M * (Real.log N)⁻¹ * τ * (N : ℝ) →
  (∑ t : Fin N, f t) = fourierCoeff f ⟨0, hN⟩ →
  (μ {s | uniqueTvMinimizer f (Ω s)}).toReal ≥ 1 - C * (N : ℝ) ^ (-M)

end Audit.A3832s3
