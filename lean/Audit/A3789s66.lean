import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s66

def eSeq (i : ℕ) : ℕ → ℚ := fun j => if j = i then 1 else 0
def supp (rho : ℕ → ℚ) : Set ℕ := {i | rho i ≠ 0}
def IsMinIdx (rho : ℕ → ℚ) (delta : ℤ) : Prop :=
  (∀ i : ℕ, rho i ≠ 0 → delta ≤ (i : ℤ)) ∧
  ((delta = -1 ∧ ∀ i : ℕ, rho i = 0) ∨ ∃ m : ℕ, delta = (m : ℤ) ∧ rho m ≠ 0)
def IsMaxIdx (rho : ℕ → ℚ) (Delta : ℤ) : Prop :=
  (∀ i : ℕ, rho i ≠ 0 → (i : ℤ) ≤ Delta) ∧
  ((Delta = -1 ∧ ∀ i : ℕ, rho i = 0) ∨ ∃ m : ℕ, Delta = (m : ℤ) ∧ rho m ≠ 0)
def upd1 (rho : ℕ → ℚ) (d D : ℕ) : ℕ → ℚ :=
  fun j => rho j - rho d * eSeq d j - ((d : ℚ) / (D : ℚ)) * rho d * eSeq D j
def upd2 (rho : ℕ → ℚ) (d D : ℕ) : ℕ → ℚ :=
  fun j => rho j - ((D : ℚ) / (d : ℚ)) * rho D * eSeq d j - rho D * eSeq D j
def Step (rho rho' : ℕ → ℚ) : Prop :=
  ∃ d D : ℕ, IsMinIdx rho (d : ℤ) ∧ IsMaxIdx rho (D : ℤ) ∧
    (((d : ℚ) * rho d ≤ (D : ℚ) * rho D) ∧ rho' = upd1 rho d D ∨
     ((D : ℚ) * rho D ≤ (d : ℚ) * rho d) ∧ rho' = upd2 rho d D)
def claim_1 : Prop :=
  ∀ (lam : ℝ) (rho : ℕ → ℚ),
    0 < lam →
    (∀ i : ℕ, 0 ≤ rho i) →
    (∃ N : ℕ, ∀ i : ℕ, N ≤ i → rho i = 0) →
    (∀ d D : ℕ, IsMinIdx rho (d : ℤ) → IsMaxIdx rho (D : ℤ) →
      (d : ℚ) * rho d ≤ (D : ℚ) * rho D →
      supp (upd1 rho d D) ⊂ supp rho ∧
      (supp (upd1 rho d D)).ncard < (supp rho).ncard) ∧
    (∀ d D : ℕ, IsMinIdx rho (d : ℤ) → IsMaxIdx rho (D : ℤ) →
      (D : ℚ) * rho D ≤ (d : ℚ) * rho d →
      supp (upd2 rho d D) ⊂ supp rho ∧
      (supp (upd2 rho d D)).ncard < (supp rho).ncard) ∧
    ¬ ∃ seq : ℕ → ℕ → ℚ, seq 0 = rho ∧ ∀ k : ℕ, Step (seq k) (seq (k + 1))

end Audit.A3789s66
