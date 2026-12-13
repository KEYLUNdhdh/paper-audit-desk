import Mathlib

set_option autoImplicit false

namespace Audit.A2916s5

def degAt {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter (fun e => i ∈ e)).card

def UniformHyp {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, e.card = k

def CoredHyp {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, ∃ ie ∈ e, degAt E ie = 1

def OddBipartite {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  E = ∅ ∨ ∃ V1 V2 : Finset (Fin n), V1 ∪ V2 = Finset.univ ∧ Disjoint V1 V2 ∧ V1.Nonempty ∧ V2.Nonempty ∧ ∀ e ∈ E, Odd (e ∩ V1).card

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
  ∀ (n k : ℕ), 3 ≤ k → k ≤ n → Even k → ∀ E : Finset (Finset (Fin n)), UniformHyp k E → E.Nonempty → CoredHyp E → OddBipartite E ∧ ∀ a b : ℝ, IsLargestL k E a → IsLargestQ k E b → a = b

end Audit.A2916s5
