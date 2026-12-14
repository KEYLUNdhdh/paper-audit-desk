import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s19

def Ck (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), s i * s (i + k)
def energy (N : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (N - 1), (Ck N s k) ^ 2
def compSeq (s : ℕ → ℤ) : ℕ → ℤ := fun i => -s i
def revSeq (N : ℕ) (s : ℕ → ℤ) : ℕ → ℤ := fun i => s (N + 1 - i)
def altSeq (s : ℕ → ℤ) : ℕ → ℤ := fun i => if Even i then -s i else s i
def claim_1 : Prop :=
  ∀ (N k : ℕ) (s : ℕ → ℤ),
    1 ≤ k → k < N →
    (∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) →
    Ck N (compSeq s) k = Ck N s k ∧
    Ck N (revSeq N s) k = Ck N s k ∧
    (Even k → Ck N (altSeq s) k = Ck N s k) ∧
    (Odd k → Ck N (altSeq s) k = -Ck N s k) ∧
    energy N (compSeq s) = energy N s ∧
    energy N (revSeq N s) = energy N s ∧
    energy N (altSeq s) = energy N s

end Audit.A3489s19
