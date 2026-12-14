import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s65

def eSeq (i : ℕ) : ℕ → ℚ := fun j => if j = i then 1 else 0
def PComp (a b : ℕ) (lam : ℝ) : ℝ := (1 + lam) ^ a + (1 + lam) ^ b - 1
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
def claim_1 : Prop :=
  ∃ fmax : (ℕ → ℚ) → ℝ → ℝ,
    ∀ (lam : ℝ) (rho : ℕ → ℚ) (delta Delta : ℤ),
      0 < lam →
      (∀ i : ℕ, 0 ≤ rho i) →
      (∃ N : ℕ, ∀ i : ℕ, N ≤ i → rho i = 0) →
      IsMinIdx rho delta →
      IsMaxIdx rho Delta →
      (delta = -1 → fmax rho lam = (2 : ℝ) ^ (rho 0 : ℝ)) ∧
      (∀ d D : ℕ, delta = (d : ℤ) → Delta = (D : ℤ) → delta ≠ -1 →
        (d : ℚ) * rho d ≤ (D : ℚ) * rho D →
        fmax rho lam =
          (PComp d D lam) ^ ((rho d : ℝ) / (D : ℝ)) * fmax (upd1 rho d D) lam) ∧
      (∀ d D : ℕ, delta = (d : ℤ) → Delta = (D : ℤ) → delta ≠ -1 →
        (D : ℚ) * rho D ≤ (d : ℚ) * rho d →
        fmax rho lam =
          (PComp d D lam) ^ ((rho D : ℝ) / (d : ℝ)) * fmax (upd2 rho d D) lam)

end Audit.A3789s65
