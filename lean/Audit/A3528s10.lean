import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s10

def hasPST {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ ∃ U : Matrix (Fin n) (Fin n) ℂ,
    (∀ i : Fin n, U i u = if i = u then 1 else 0) ∧
    (∀ i : Fin n, U i v = if i = v then 1 else 0) ∧
    τ ≥ 0

def isDistanceRegularDiam2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧
  (∀ i j : Fin n, A i j = 0 ∨ A i j = 1) ∧
  (∀ i : Fin n, A i i = 0) ∧
  (∃ k : ℕ, ∀ i : Fin n, Finset.univ.sum (fun j => A i j) = (k : ℝ)) ∧
  (∃ a c : ℕ,
    (∀ i j : Fin n, i ≠ j → A i j = 1 →
      Finset.univ.sum (fun k => A i k * A k j) = (a : ℝ)) ∧
    (∀ i j : Fin n, i ≠ j → A i j = 0 →
      Finset.univ.sum (fun k => A i k * A k j) = (c : ℝ))) ∧
  n > 2

def isComplementUnionK2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Prop :=
  n = 2 * m ∧
  ∃ e : Fin n ≃ Fin m × Bool,
    ∀ i j : Fin n,
      A i j =
        if ((e i).1 = (e j).1 ∧ (e i).2 = (e j).2) then 0 else 1

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    isDistanceRegularDiam2 A →
    ((∃ τ : ℝ, τ ≥ 0 ∧ hasPST A τ) ↔
      (∃ m : ℕ, Even m ∧ isComplementUnionK2 A m)) ∧
    (∀ m : ℕ, Even m → isComplementUnionK2 A m → hasPST A (Real.pi / 2))

end Audit.A3528s10
