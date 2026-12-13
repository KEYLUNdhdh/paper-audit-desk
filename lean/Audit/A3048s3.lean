import Mathlib

set_option autoImplicit false

namespace Audit.A3048s3

def IsToeplitz {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ t : ℤ → ℂ, ∀ i j : Fin n, T i j = t (j.val - i.val)

def IsCirculant {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ c : ℤ → ℂ,
    (∀ i j : Fin m, C i j = c (j.val - i.val)) ∧
    ∀ k : ℤ, c (k + (m : ℤ)) = c k

def canonicalProjection (m n : ℕ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j => if i = j ∧ i.val < n then 1 else 0

def compression (m n : ℕ)
    (C : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j =>
    if h : i.val < m ∧ j.val < m then
      C ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else
      0

def claim_1 : Prop :=
  ∀ m n : ℕ, 0 < n → 0 < m → 2 * n ≤ m + 1 →
    ∀ T : Matrix (Fin n) (Fin n) ℂ, IsToeplitz T →
      ∃ C : Matrix (Fin m) (Fin m) ℂ,
        IsCirculant C ∧ T = compression m n C

end Audit.A3048s3
