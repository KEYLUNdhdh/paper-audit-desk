import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s69

open Finset
def tensorOf5 {n : ℕ} (A : Fin n → Fin n → ℝ) : Fin n → Fin n → Fin n → Fin n → ℝ :=
  fun i j k l => if i = k ∧ j = l then A i j else 0
def gramEq {n : ℕ} (S : Fin n → Fin n → Fin n → Fin n → ℝ) (r : ℕ)
    (w : ℕ → Fin n → ℝ) : Prop :=
  ∀ i j k l, S i j k l = ∑ p ∈ range r, w p i * w p j * w p k * w p l
def gramEqA {n : ℕ} (A : Fin n → Fin n → ℝ) (r : ℕ) (w : ℕ → Fin n → ℝ) : Prop :=
  ∀ i j, A i j = ∑ p ∈ range r, (w p i) ^ 2 * (w p j) ^ 2
def grammian {n : ℕ} (S : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∃ r : ℕ, ∃ w : ℕ → Fin n → ℝ, gramEq S r w
def claim_1 : Prop :=
  ∀ n : ℕ, ∀ A : Fin n → Fin n → ℝ, (∀ i j, A i j = A j i) →
    let S := tensorOf5 A
    grammian S ↔ ∃ r : ℕ, ∃ w : ℕ → Fin n → ℝ,
      (gramEq S r w ↔ gramEqA A r w) ∧
      (∀ i j k l, S i j k l =
        ∑ p ∈ range r, w p i * w p j * w p k * w p l) ∧
      (∀ i j, A i j = ∑ p ∈ range r, (w p i) ^ 2 * (w p j) ^ 2)

end Audit.A3816s69
