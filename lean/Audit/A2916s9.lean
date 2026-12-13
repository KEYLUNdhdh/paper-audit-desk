import Mathlib

set_option autoImplicit false

namespace Audit.A2916s9

def degAt {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter (fun e => i ∈ e)).card

def UniformHyp {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, e.card = k

def HEigL {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i : Fin n, lam * x i ^ (k - 1) = (degAt E i : ℝ) * x i ^ (k - 1) - ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s

def IsPowerHypergraph {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ B : Finset (Finset (Fin n)), (∀ b ∈ B, b.card = 2) ∧ (∀ b ∈ B, ∃ e ∈ E, b ⊆ e) ∧ ∀ e ∈ E, ∃ b ∈ B, b ⊆ e ∧ (e \ b).card + 2 = k ∧ ∀ v ∈ e, v ∉ b → degAt E v = 1

def claim_1 : Prop :=
  ∀ (n k : ℕ), 3 ≤ k → k ≤ n → Odd k → ∀ E : Finset (Finset (Fin n)), UniformHyp k E → E.Nonempty → IsPowerHypergraph k E → ∀ (x : Fin n → ℝ) (lam : ℝ), lam ≠ 1 → HEigL k E lam x → ∀ e ∈ E,
    ((∀ i : Fin n, i ∈ e → degAt E i = 1 → (1 - lam) * x i = x i) ∧ (∀ i : Fin n, i ∈ e → 1 < degAt E i → (∀ j ∈ e, 1 < degAt E j → j = i) → ∀ s : Fin n, s ∈ e → degAt E s = 1 → x s ≠ 0 → (1 - lam) * x s = x i) ∧ (∀ i j : Fin n, i ∈ e → j ∈ e → i ≠ j → 1 < degAt E i → 1 < degAt E j → (∀ t ∈ e, 1 < degAt E t → t = i ∨ t = j) → ∀ s : Fin n, s ∈ e → degAt E s = 1 → x s ≠ 0 → x i * x j = (1 - lam) * x s ^ 2))

end Audit.A2916s9
