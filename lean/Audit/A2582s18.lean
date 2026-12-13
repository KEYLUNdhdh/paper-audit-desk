import Mathlib

set_option autoImplicit false

namespace Audit.A2582s18

noncomputable def xiQ (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

noncomputable def Rseq (q L : ℕ) (a b : ℕ → ℤ) (τ : ℤ) : ℂ :=
  if 0 ≤ τ ∧ τ ≤ (L : ℤ) - 1 then
    Finset.sum (Finset.range (L - τ.toNat)) (fun i => (xiQ q) ^ (a i - b (i + τ.toNat)))
  else if 1 - (L : ℤ) ≤ τ ∧ τ ≤ -1 then
    Finset.sum (Finset.range (L - (-τ).toNat)) (fun i => (xiQ q) ^ (a (i + (-τ).toNat) - b i))
  else
    0

noncomputable def Rset (q N L : ℕ) (A B : ℕ → ℕ → ℤ) (τ : ℤ) : ℂ :=
  Finset.sum (Finset.range N) (fun n => Rseq q L (A n) (B n) τ)

def IsQarySet (q N L : ℕ) (A : ℕ → ℕ → ℤ) : Prop :=
  ∀ n, n < N → ∀ i, i < L → 0 ≤ A n i ∧ A n i < (q : ℤ)

def IsCSS (q N L : ℕ) (A : ℕ → ℕ → ℤ) : Prop :=
  IsQarySet q N L A ∧ ∀ τ : ℤ, τ ≠ 0 → Rset q N L A A τ = 0

def IsESCSS (q N L : ℕ) (A : ℕ → ℕ → ℤ) : Prop :=
  IsQarySet q N L A ∧
    ∀ τ : ℤ, Even τ → 1 < |τ| → |τ| ≤ (L : ℤ) - 1 → Rset q N L A A τ = 0

def IsCCC (q M L : ℕ) (S : ℕ → ℕ → ℕ → ℤ) : Prop :=
  (∀ m, m < M → IsQarySet q M L (S m)) ∧
  (∀ i, i < M → ∀ j, j < M → i ≠ j → ∀ τ : ℤ, 0 ≤ |τ| → |τ| ≤ (L : ℤ) - 1 →
    Rset q M L (S i) (S j) τ = 0) ∧
  (∀ i, i < M → ∀ τ : ℤ, 1 ≤ |τ| → |τ| ≤ (L : ℤ) - 1 →
    Rset q M L (S i) (S i) τ = 0) ∧
  (∀ i, i < M → Rset q M L (S i) (S i) 0 = (M : ℂ) * (L : ℂ))

def InterleaveSeq (a b : ℕ → ℤ) : ℕ → ℤ :=
  fun n => if n % 2 = 0 then a (n / 2) else b (n / 2)

def InterleavedSet (S : ℕ → ℕ → ℕ → ℤ) (m : ℕ) : ℕ → ℕ → ℤ :=
  fun k => InterleaveSeq (S m (2 * k)) (S m (2 * k + 1))

def claim_1 : Prop :=
  ∀ (q M L : ℕ) (S : ℕ → ℕ → ℕ → ℤ),
    Even M →
    IsCCC q M L S →
    (∀ m, m < M → IsCSS q M L (S m)) →
    ∀ m, m < M → IsESCSS q (M / 2) (2 * L) (InterleavedSet S m)

end Audit.A2582s18
