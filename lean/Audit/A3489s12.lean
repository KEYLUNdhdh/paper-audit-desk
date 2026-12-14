import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s12

def CkSeq (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N - k), s (i + 1) * s (i + 1 + k)

def ckFixed (N m : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N - k),
    if ((i + 1 ≤ m ∨ N - m < i + 1) ∧ (i + 1 + k ≤ m ∨ N - m < i + 1 + k)) then
      s (i + 1) * s (i + 1 + k)
    else
      0

def fkProd (N m k : ℕ) : ℤ :=
  ((N : ℤ) - (k : ℤ)) - 2 * max ((m : ℤ) - (k : ℤ)) 0
    - max ((k : ℤ) - (N : ℤ) + 2 * (m : ℤ)) 0

def bkBound (N k : ℕ) : ℤ :=
  ((N - k) % 2 : ℤ)

def mod4Rep (x : ℤ) : ℤ :=
  if x % 4 = 3 then -1 else x % 4

def claim_1 : Prop :=
  ∀ (N m k : ℕ) (s : ℕ → ℤ),
    m ≤ N →
    1 ≤ k →
    k < N →
    (k ≤ m ∨ (m < k ∧ k < N - m)) →
    (∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) →
    (if k ≤ m then
       max |mod4Rep ((N : ℤ) - CkSeq N s (N - k))|
         (|ckFixed N m s k| - fkProd N m k)
     else
       max (bkBound N k) (|ckFixed N m s k| - fkProd N m k))
      ≤ |CkSeq N s k|

end Audit.A3489s12
