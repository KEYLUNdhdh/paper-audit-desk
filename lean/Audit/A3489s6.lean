import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s6

def Cval (N k : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.Ico 1 (N - k + 1), s i * s (i + k)

def bkval (N k : ℕ) : ℤ :=
  ((N - k) % 2 : ℕ)

def fhatval (N m k : ℕ) : ℤ :=
  if N - m ≤ k then 0
  else if N ≤ 2 * k then 2 * ((N : ℤ) - (m : ℤ) - (k : ℤ))
  else (N : ℤ) - 2 * (m : ℤ)

def Compat (N m : ℕ) (s t : ℕ → ℤ) : Prop :=
  (∀ i ∈ Finset.Ico 1 (N + 1), t i = 1 ∨ t i = -1) ∧
    ∀ i ∈ Finset.Ico 1 (N + 1), i ≤ m ∨ N - m < i → t i = s i

def claim_1 : Prop :=
  ∀ (N m k : ℕ) (s sstar : ℕ → ℤ) (mf : ℤ),
    2 * m ≤ N →
    k < N →
    (∀ i ∈ Finset.Ico 1 (N + 1), s i = 1 ∨ s i = -1) →
    (∀ i ∈ Finset.Ico 1 (N + 1), sstar i = 1 ∨ sstar i = -1) →
    (∀ i ∈ Finset.Ico 1 (N + 1), i ≤ m ∨ N - m < i → sstar i = s i) →
    ((∀ t : ℕ → ℤ, Compat N m s t → mf ≤ |Cval N k t|) ∧
      (∃ t : ℕ → ℤ, Compat N m s t ∧ |Cval N k t| = mf)) →
    mf ≥ max (bkval N k) (|Cval N k sstar| - 2 * fhatval N m k)

end Audit.A3489s6
