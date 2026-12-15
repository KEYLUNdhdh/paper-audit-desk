import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s7

def spinC (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico 1 (N - k + 1), s i * s (i + k)
def FreeSeq (N m : ℕ) (s : ℕ → ℤ) : Type :=
  { t : ℕ → ℤ //
      (∀ i : ℕ, i ≤ m ∨ N - m < i → t i = s i) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ N → t i = 1 ∨ t i = -1) }
def fixedC (N m : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico 1 (N - k + 1),
    if (i ≤ m ∨ N - m < i) ∧ (i + k ≤ m ∨ N - m < i + k) then s i * s (i + k) else 0
def fkInt (N m k : ℕ) : ℤ :=
  ((N : ℤ) - k) - 2 * max ((m : ℤ) - k) 0 - max ((k : ℤ) - N + 2 * m) 0
def bkInt (N k : ℕ) : ℤ :=
  (((N - k) % 2 : ℕ) : ℤ)
def claim_1 : Prop :=
  ∀ N m : ℕ, ∀ s : ℕ → ℤ, ∀ k : ℕ,
    2 * m ≤ N →
    (∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) →
    max (bkInt N k) (|fixedC N m s k| - fkInt N m k) ≤
      ⨅ t : FreeSeq N m s, |spinC N t.1 k| ∧
    (N - m ≤ k → fixedC N m s k = spinC N s k)

end Audit.A3489s7
