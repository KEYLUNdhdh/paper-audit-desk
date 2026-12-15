import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s19

def correlation (s : ℤ → ℤ) (N k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), s i * s (i + k)

def energy (s : ℤ → ℤ) (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (N - 1), (correlation s N k) ^ 2

def reversed (s : ℤ → ℤ) (N : ℕ) (i : ℤ) : ℤ :=
  s (N + 1 - i)

def complemented (s : ℤ → ℤ) (i : ℤ) : ℤ :=
  -s i

def alternateComplemented (s : ℤ → ℤ) (i : ℤ) : ℤ :=
  if i % 2 = 1 then -s i else s i

def claim_1 : Prop :=
  ∀ (N : ℕ) (s : ℤ → ℤ),
    0 < N →
    (∀ i ∈ Finset.Icc 1 N, s i = 1 ∨ s i = -1) →
    (∀ k : ℕ,
      correlation (reversed s N) N k = correlation s N k) ∧
    (∀ k : ℕ,
      correlation (complemented s) N k = correlation s N k) ∧
    (∀ k : ℕ,
      correlation (alternateComplemented s) N k =
        if k % 2 = 0 then correlation s N k else -correlation s N k) ∧
    energy (reversed s N) N = energy s N ∧
    energy (complemented s) N = energy s N ∧
    energy (alternateComplemented s) N = energy s N

end Audit.A3489s19
