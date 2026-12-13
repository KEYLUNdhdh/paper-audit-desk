import Mathlib

set_option autoImplicit false

namespace Audit.A2670s3

noncomputable def softScalar (Δ x : ℝ) : ℝ :=
  if x > Δ then x - Δ else if x < Δ then x + Δ else 0

noncomputable def softTensor {ι : Type*} (Δ : ℝ) (t : ι → ℝ) : ι → ℝ :=
  fun i => softScalar Δ (t i)

noncomputable def tensorL1 {ι : Type*} [Fintype ι] (t : ι → ℝ) : ℝ :=
  ∑ i, |t i|

noncomputable def tensorInner {ι : Type*} [Fintype ι] (t s : ι → ℝ) : ℝ :=
  ∑ i, t i * s i

noncomputable def tensorFrobSq {ι : Type*} [Fintype ι] (t : ι → ℝ) : ℝ :=
  ∑ i, (t i) ^ 2

def claim_1 : Prop :=
  ∀ {ιF ιZ : Type*} [Fintype ιF] [Fintype ιZ]
    (Dw : (ιZ → ℝ) → (ιF → ℝ)) (τ μ : ℝ) (hτμ : 0 < τ / μ)
    (Zfam : ℕ → ιZ → ℝ) (Γfam Mfam Ffam : ℕ → ιF → ℝ)
    (Δ : ℝ) (hΔ : 0 < Δ),
  ∀ k : ℕ,
    (∀ x : ℝ, softScalar Δ x = if x > Δ then x - Δ else if x < Δ then x + Δ else 0) ∧
    (∀ Fcand : ιF → ℝ,
      τ * tensorL1 (Ffam (k + 1)) +
        tensorInner (Γfam k) (fun i => Dw (Zfam (k + 1)) i - Ffam (k + 1) i) +
        μ / 2 * tensorFrobSq (fun i => Dw (Zfam (k + 1)) i - Ffam (k + 1) i) ≤
      τ * tensorL1 Fcand +
        tensorInner (Γfam k) (fun i => Dw (Zfam (k + 1)) i - Fcand i) +
        μ / 2 * tensorFrobSq (fun i => Dw (Zfam (k + 1)) i - Fcand i)) ∧
    (∀ Fcand : ιF → ℝ,
      τ * tensorL1 (Ffam (k + 1)) +
        μ / 2 * tensorFrobSq (fun i => Ffam (k + 1) i - (Dw (Zfam (k + 1)) i + Mfam k i / μ)) ≤
      τ * tensorL1 Fcand +
        μ / 2 * tensorFrobSq (fun i => Fcand i - (Dw (Zfam (k + 1)) i + Mfam k i / μ))) ∧
    Ffam (k + 1) = softTensor (τ / μ) (fun i => Dw (Zfam (k + 1)) i + Γfam k i / μ)

end Audit.A2670s3
