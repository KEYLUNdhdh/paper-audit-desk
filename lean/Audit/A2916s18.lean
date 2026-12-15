import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s18

open Finset
def deg {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter fun e => i ∈ e).card
def lapEq {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, lam * x i ^ (k - 1) = (deg E i : ℝ) * x i ^ (k - 1) -
    ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s
def IsHEig {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ lapEq k E lam x
def claim_1 : Prop :=
  ∀ (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ),
    3 ≤ k → k ≤ n → E.Nonempty →
    (∀ e ∈ E, e.card = k) →
    IsHEig k E lam → 0 ≤ lam

end Audit.A2916s18
