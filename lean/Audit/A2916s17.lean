import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s17

open Finset
def deg {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter fun e => i ∈ e).card
def lapEq {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, lam * x i ^ (k - 1) = (deg E i : ℝ) * x i ^ (k - 1) -
    ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s
def IsHyperstar {n : ℕ} (k d : ℕ) (E : Finset (Finset (Fin n))) (h : Fin n) : Prop :=
  E.card = d ∧ (∀ e ∈ E, e.card = k ∧ h ∈ e) ∧
    (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → e₁ ∩ e₂ = {h}) ∧
    (∀ v, v ≠ h → deg E v = 1) ∧ deg E h = d
def claim_1 : Prop :=
  ∀ (k n d : ℕ) (E : Finset (Finset (Fin n))) (h : Fin n) (x : Fin n → ℝ),
    3 ≤ k → k ≤ n → 2 ≤ d → h.val = 0 →
    (∀ e ∈ E, e.card = k) →
    IsHyperstar k d E h → x ≠ 0 →
    (lapEq k E 1 x ↔ x h = 0 ∧ ∑ e ∈ E, ∏ s ∈ e.erase h, x s = 0)

end Audit.A2916s17
