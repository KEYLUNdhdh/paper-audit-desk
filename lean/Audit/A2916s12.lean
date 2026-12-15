import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s12

open Finset
def deg {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter fun e => i ∈ e).card
def lapEq {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, lam * x i ^ (k - 1) = (deg E i : ℝ) * x i ^ (k - 1) -
    ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s
def IsHEig {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ lapEq k E lam x
def LargestHEig {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  IsHEig k E lam ∧ ∀ mu, IsHEig k E mu → mu ≤ lam
def PowerWith {n : ℕ} (E : Finset (Finset (Fin n))) (V0 : Finset (Fin n)) : Prop :=
  (∀ e ∈ E, (e ∩ V0).card = 2) ∧ ∀ v, v ∉ V0 → deg E v = 1
def IsHyperpath {n : ℕ} (E : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  E.card = r ∧ ∃ V0 a b, PowerWith E V0 ∧ a ∈ V0 ∧ b ∈ V0 ∧ a ≠ b ∧
    deg E a = 1 ∧ deg E b = 1 ∧ ∀ v ∈ V0, v ≠ a → v ≠ b → deg E v = 2
def claim_1 : Prop :=
  ∀ (k n r : ℕ) (E : Finset (Finset (Fin n))),
    3 ≤ k → k ≤ n → E.Nonempty →
    (∀ e ∈ E, e.card = k) →
    Odd k → 3 ≤ r → IsHyperpath E r →
    LargestHEig k E 2

end Audit.A2916s12
