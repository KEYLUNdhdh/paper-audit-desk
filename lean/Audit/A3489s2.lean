import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s2

def spinSeq (N : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ i : ℕ, i < N → s i = 1 ∨ s i = -1

def corrVal (N k : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range (N - k), s i * s (i + k)

def energyVal (N : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (N - 1), (corrVal N k s) ^ 2

def bVal (N k : ℕ) : ℤ :=
  ((N - k) % 2 : ℕ)

noncomputable def meritFactor (N : ℕ) (s : ℕ → ℤ) : ℝ :=
  (N : ℝ) ^ 2 / (2 * (energyVal N s : ℝ))

noncomputable def barkerMerit (N : ℕ) : ℝ :=
  if N % 2 = 0 then (N : ℝ) else (N : ℝ) ^ 2 / ((N : ℝ) - 1)

def claim_1 : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℤ),
    spinSeq N s →
    (∀ k : ℕ, 1 ≤ k → k < N → |corrVal N k s| = bVal N k) →
    meritFactor N s = barkerMerit N ∧
    (Even N → barkerMerit N = (N : ℝ)) ∧
    (¬ Even N → barkerMerit N = (N : ℝ) ^ 2 / ((N : ℝ) - 1))

end Audit.A3489s2
