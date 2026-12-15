import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s3

noncomputable def entropyOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : ℝ :=
  if h : M.IsHermitian then
    -∑ i, h.eigenvalues i * Real.logb 2 (h.eigenvalues i)
  else
    0

def isDensityMatrix {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.IsHermitian ∧ Matrix.trace ρ = 1 ∧
    ∀ x : Fin d → ℂ, 0 ≤ (∑ i, starRingEnd ℂ (x i) * (Matrix.mulVec ρ x) i).re

def channelOf {d dout c : ℕ} (A : Fin c → Matrix (Fin dout) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin dout) (Fin dout) ℂ :=
  ∑ k, A k * ρ * Matrix.conjTranspose (A k)

def channelPow {d dout c : ℕ} (A : Fin c → Matrix (Fin dout) (Fin d) ℂ) (n : ℕ)
    (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    Matrix (Fin n → Fin dout) (Fin n → Fin dout) ℂ :=
  Matrix.of fun s t => ∑ β : Fin n → Fin c, ∑ a : Fin n → Fin d,
    ∑ b : Fin n → Fin d, (∏ i, A (β i) (s i) (a i)) * X a b *
      (starRingEnd ℂ) (∏ i, A (β i) (t i) (b i))

def tensorVector {d n : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (s : Fin n → Fin d) : (Fin n → Fin d) → ℂ :=
  fun a => ∏ i, U (a i) (s i)

def isNormalizedProjectionOnto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Submodule ℂ (ι → ℂ)) (P : Matrix ι ι ℂ) : Prop :=
  P.IsHermitian ∧
    (∀ x : ι → ℂ, Matrix.mulVec P x ∈ T) ∧
    (∀ x : ι → ℂ, x ∈ T →
      Matrix.mulVec P x = ((Module.finrank ℂ T : ℂ))⁻¹ • x)

def claim_1 : Prop :=
  ∀ (d dout denv c e : ℕ), 0 < d →
    ∀ (ρ : Matrix (Fin d) (Fin d) ℂ),
    ∀ (A : Fin c → Matrix (Fin dout) (Fin d) ℂ),
    ∀ (B : Fin e → Matrix (Fin denv) (Fin d) ℂ),
      isDensityMatrix ρ →
      (∑ k, Matrix.conjTranspose (A k) * A k) = 1 →
      (∑ k, Matrix.conjTranspose (B k) * B k) = 1 →
      ∃ (U : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ)
        (T : ∀ n : ℕ, Submodule ℂ ((Fin n → Fin d) → ℂ))
        (P : ∀ n : ℕ, Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
        (δ : ℕ → ℝ),
        Matrix.conjTranspose U * U = 1 ∧
        U * Matrix.conjTranspose U = 1 ∧
        ρ = U * Matrix.diagonal (fun j => (lam j : ℂ)) * Matrix.conjTranspose U ∧
        (∀ n, 0 < δ n ∧
          T n = Submodule.span ℂ
            {w : (Fin n → Fin d) → ℂ |
              ∃ s : Fin n → Fin d,
                (∀ j : Fin d,
                  |((Finset.univ.filter (fun i => s i = j)).card : ℝ) - lam j * (n : ℝ)| <
                    δ n * (n : ℝ)) ∧
                w = tensorVector U s} ∧
          isNormalizedProjectionOnto (T n) (P n)) ∧
        Filter.Tendsto
          (fun n : ℕ => (n : ℝ)⁻¹ * (Module.finrank ℂ (T n) : ℝ))
          Filter.atTop (nhds (entropyOf ρ)) ∧
        Filter.Tendsto
          (fun n : ℕ => (n : ℝ)⁻¹ * entropyOf (channelPow A n (P n)))
          Filter.atTop (nhds (entropyOf (channelOf A ρ))) ∧
        Filter.Tendsto
          (fun n : ℕ => (n : ℝ)⁻¹ * entropyOf (channelPow B n (P n)))
          Filter.atTop (nhds (entropyOf (channelOf B ρ)))

end Audit.A3828s3
