import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s4

def spinC (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico 1 (N - k + 1), s i * s (i + k)
def FreeSeq (N m : ℕ) (s : ℕ → ℤ) : Type :=
  { t : ℕ → ℤ //
      (∀ i : ℕ, i ≤ m ∨ N - m < i → t i = s i) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ N → t i = 1 ∨ t i = -1) }
def claim_1 : Prop :=
  ∀ N m : ℕ, ∀ s : ℕ → ℤ,
    2 * m ≤ N →
    (∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) →
    (∑ k ∈ Finset.Ico 1 N, ⨅ t : FreeSeq N m s, (spinC N t.1 k) ^ 2) =
      (∑ k ∈ Finset.Ico 1 N, (⨅ t : FreeSeq N m s, |spinC N t.1 k|) ^ 2) ∧
    (∑ k ∈ Finset.Ico 1 N, ⨅ t : FreeSeq N m s, (spinC N t.1 k) ^ 2) ≤
      ⨅ t : FreeSeq N m s, ∑ k ∈ Finset.Ico 1 N, (spinC N t.1 k) ^ 2

end Audit.A3489s4
