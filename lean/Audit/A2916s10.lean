import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s10

open Finset
def deg {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter fun e => i ∈ e).card
def lapEq {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, lam * x i ^ (k - 1) = (deg E i : ℝ) * x i ^ (k - 1) -
    ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s
def PowerWith {n : ℕ} (E : Finset (Finset (Fin n))) (V0 : Finset (Fin n)) : Prop :=
  (∀ e ∈ E, (e ∩ V0).card = 2) ∧ ∀ v, v ∉ V0 → deg E v = 1
def IsPower {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  ∃ V0, PowerWith E V0
def claim_1 : Prop :=
  ∀ (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ),
    3 ≤ k → k ≤ n → E.Nonempty →
    (∀ e ∈ E, e.card = k) →
    Odd k → IsPower E → x ≠ 0 → lapEq k E lam x → 1 < lam →
    ∀ e ∈ E,
      (∀ i ∈ e, ∀ s ∈ e, (∀ v ∈ e, 1 < deg E v ↔ v = i) → deg E s = 1 → x s ≠ 0 → x i * x s < 0) ∧
      (∀ i ∈ e, ∀ j ∈ e, ∀ s ∈ e, i ≠ j →
        (∀ v ∈ e, 1 < deg E v ↔ v = i ∨ v = j) → deg E s = 1 → x s ≠ 0 → x i * x j < 0)

end Audit.A2916s10
