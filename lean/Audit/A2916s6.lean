import Mathlib

set_option autoImplicit false

namespace Audit.A2916s6

def degAt {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter (fun e => i ∈ e)).card

def UniformHyp {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, e.card = k

def CoredHyp {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, ∃ ie ∈ e, degAt E ie = 1

def HEigL {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i : Fin n, lam * x i ^ (k - 1) = (degAt E i : ℝ) * x i ^ (k - 1) - ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s

def HEigQ {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i : Fin n, lam * x i ^ (k - 1) = (degAt E i : ℝ) * x i ^ (k - 1) + ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s

def IsHEigL {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, HEigL k E lam x

def IsHEigQ {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, HEigQ k E lam x

def IsLargestL {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (mu : ℝ) : Prop :=
  IsHEigL k E mu ∧ ∀ lam : ℝ, IsHEigL k E lam → lam ≤ mu

def IsLargestQ {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (mu : ℝ) : Prop :=
  IsHEigQ k E mu ∧ ∀ lam : ℝ, IsHEigQ k E lam → lam ≤ mu

def claim_1 : Prop :=
  ∀ (n k : ℕ), 3 ≤ k → k ≤ n → Even k → ∀ E : Finset (Finset (Fin n)), UniformHyp k E → E.Nonempty → CoredHyp E → ∀ sel : Finset (Fin n) → Fin n, (∀ e ∈ E, sel e ∈ e ∧ degAt E (sel e) = 1) →
    (∀ lamQ lamL : ℝ, IsLargestQ k E lamQ → IsLargestL k E lamL → ∀ x : Fin n → ℝ, (∀ i : Fin n, 0 ≤ x i) → HEigQ k E lamQ x → ∃ y : Fin n → ℝ, HEigL k E lamL y ∧ (∀ e ∈ E, y (sel e) = - x (sel e)) ∧ ∀ j : Fin n, (∀ e ∈ E, sel e ≠ j) → y j = x j) ∧
    (∀ lamL lamQ : ℝ, IsLargestL k E lamL → IsLargestQ k E lamQ → ∀ x : Fin n → ℝ, HEigL k E lamL x → ∃ y : Fin n → ℝ, (∀ i : Fin n, 0 ≤ y i) ∧ HEigQ k E lamQ y ∧ ∀ j : Fin n, ∀ i : Fin n, y i = |x i|)

end Audit.A2916s6
