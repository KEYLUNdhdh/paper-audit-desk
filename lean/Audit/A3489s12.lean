import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s12

def Bk (N k : ℕ) : ℤ :=
  ((N : ℤ) - (k : ℤ)) % 2

def mod4rep (x : ℤ) : ℤ :=
  if x % 4 = 3 then -1 else x % 4

def Cval (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), s i * s (i + k)

def cval (N m k : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ i ∈ (Finset.Icc 1 (N - k)).filter (fun i => (i ≤ m ∨ N - m < i) ∧ (i + k ≤ m ∨ N - m < i + k)), s i * s (i + k)

def fval (N m k : ℕ) : ℤ :=
  ((N : ℤ) - (k : ℤ)) - 2 * max ((m : ℤ) - (k : ℤ)) 0 - max ((k : ℤ) - (N : ℤ) + 2 * (m : ℤ)) 0

def claim_1 : Prop :=
  ∀ (N m k : ℕ) (s : ℕ → ℤ),
    2 * m ≤ N →
    1 ≤ k →
    k < N →
    (∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) →
    ((k ≤ m →
      max |mod4rep ((N : ℤ) - Cval N s (N - k))| (|cval N m k s| - fval N m k) ≤ |Cval N s k|) ∧
     ((m < k ∧ k < N - m) →
      max (Bk N k) (|cval N m k s| - fval N m k) ≤ |Cval N s k|))

end Audit.A3489s12
