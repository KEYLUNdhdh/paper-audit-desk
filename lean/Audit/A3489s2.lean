import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s2

def Ck (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), s i * s (i + k)
def bk (N k : ℕ) : ℤ := ((N - k) % 2 : ℕ)
def energy (N : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (N - 1), (Ck N s k) ^ 2
def merit (N : ℕ) (s : ℕ → ℤ) : ℚ :=
  ((N : ℚ) ^ 2) / (2 * (energy N s : ℚ))
def claim_1 : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℤ),
    2 ≤ N →
    (∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) →
    (∀ k : ℕ, 1 ≤ k → k < N → Int.natAbs (Ck N s k) = bk N k) →
    merit N s = if Even N then (N : ℚ) else ((N : ℚ) ^ 2) / ((N : ℚ) - 1)

end Audit.A3489s2
