import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s3

noncomputable def vonNeumannEntropy {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  if h : A.IsHermitian then
    -∑ i, Real.logb 2 (h.eigenvalues i) * h.eigenvalues i
  else
    0

noncomputable def eigenvalueOf {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (j : ι) : ℝ :=
  if h : A.IsHermitian then h.eigenvalues j else 0

def IsPSD {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Prop :=
  A.IsHermitian ∧
    ∀ x : ι → ℂ,
      0 ≤ (∑ i : ι, ∑ j : ι, starRingEnd ℂ (x i) * (A i j * x j)).re

def IsDensityMatrix {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : Prop :=
  IsPSD ρ ∧ ρ.trace = 1

def ampliatedMap {κ α β : Type} [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (A : Matrix (κ × α) (κ × α) ℂ) : Matrix (κ × β) (κ × β) ℂ :=
  Matrix.of fun p q =>
    Φ (Matrix.of fun i j => A (p.1, i) (q.1, j)) p.2 q.2

def IsCompletelyPositiveTracePreserving {α β : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Prop :=
  (∀ A : Matrix α α ℂ, (Φ A).trace = A.trace) ∧
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (A : Matrix (κ × α) (κ × α) ℂ),
    IsPSD A → IsPSD (ampliatedMap Φ A)

def singleEntryMatrix {α : Type} [DecidableEq α]
    (r s : α) : Matrix α α ℂ :=
  Matrix.of fun i j => if i = r ∧ j = s then (1 : ℂ) else 0

def channelCoefficient {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (r s : α) (b a : β) : ℂ :=
  Φ (singleEntryMatrix r s) b a

def tensorPowerMap {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (n : ℕ)
    (A : Matrix (Fin n → α) (Fin n → α) ℂ) :
    Matrix (Fin n → β) (Fin n → β) ℂ :=
  Matrix.of fun y x =>
    ∑ u : Fin n → α, ∑ v : Fin n → α,
      (∏ i : Fin n, channelCoefficient Φ (v i) (u i) (y i) (x i)) * A v u

def IsFrequencyTypicalSubspace {α : Type} [Fintype α] [DecidableEq α]
    (ρ : Matrix α α ℂ) (n : ℕ)
    (T : Submodule ℂ ((Fin n → α) → ℂ)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    T = Submodule.span ℂ
      {v : (Fin n → α) → ℂ | ∃ s : Fin n → α,
        (∀ j : α,
          |((Finset.univ.filter (fun i => s i = j)).card : ℝ) -
            eigenvalueOf ρ j * (n : ℝ)| <
            δ * (n : ℝ)) ∧
        v = Pi.single s 1}

noncomputable def normalizedProjection {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Submodule ℂ (ι → ℂ)) : Matrix ι ι ℂ := by
  classical
  exact ((Module.finrank ℂ T : ℂ))⁻¹ •
    Matrix.diagonal (fun s => if Pi.single s (1 : ℂ) ∈ T then 1 else 0)

def claim_1 : Prop :=
  ∀ (d dOut dEnv : ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ),
    IsDensityMatrix ρ →
    ∀ (chanN : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin dOut) (Fin dOut) ℂ)
      (chanE : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin dEnv) (Fin dEnv) ℂ),
      IsCompletelyPositiveTracePreserving chanN →
      IsCompletelyPositiveTracePreserving chanE →
      ∃ T : ∀ n : ℕ, Submodule ℂ ((Fin n → Fin d) → ℂ),
        (∀ n : ℕ, IsFrequencyTypicalSubspace ρ n (T n)) ∧
        Filter.Tendsto
          (fun n : ℕ => (1 / (n : ℝ)) * (Module.finrank ℂ (T n) : ℝ))
          Filter.atTop (nhds (vonNeumannEntropy ρ)) ∧
        Filter.Tendsto
          (fun n : ℕ => (1 / (n : ℝ)) *
            vonNeumannEntropy (tensorPowerMap chanN n (normalizedProjection (T n))))
          Filter.atTop (nhds (vonNeumannEntropy (chanN ρ))) ∧
        Filter.Tendsto
          (fun n : ℕ => (1 / (n : ℝ)) *
            vonNeumannEntropy (tensorPowerMap chanE n (normalizedProjection (T n))))
          Filter.atTop (nhds (vonNeumannEntropy (chanE ρ)))

end Audit.A3828s3
