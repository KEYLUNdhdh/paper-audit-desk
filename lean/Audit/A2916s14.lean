import Mathlib

set_option autoImplicit false

namespace Audit.A2916s14

def degFin {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter fun e => i ∈ e).card
def isKUniformFin {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, e.card = k
def isHyperstarFin (k d n : ℕ) (E : Finset (Finset (Fin n))) (h : Fin n) : Prop :=
  E.card = d ∧ isKUniformFin k E ∧ (∀ e ∈ E, h ∈ e) ∧ degFin E h = d ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
    ∀ v ∈ e₁ ∩ e₂, v = h) ∧
  (∀ v : Fin n, v ≠ h → degFin E v = 1)
def lapActionFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (degFin E i : ℝ) * (x i) ^ (k - 1) - ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s
def HEigenpairFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i, lam * (x i) ^ (k - 1) = lapActionFin k E x i
def claim_1 : Prop :=
  ∀ (n k d : ℕ) (E : Finset (Finset (Fin n))) (h : Fin n) (hn : 0 < n) (lam : ℝ) (x : Fin n → ℝ),
    h = ⟨0, hn⟩ → 3 ≤ k → k ≤ n → 2 ≤ d → E.Nonempty →
    isHyperstarFin k d n E h → HEigenpairFin k E lam x → lam ≠ 1 →
    (∀ i j : Fin n, i.val ≥ 1 → j.val ≥ 1 →
      (∃ e ∈ E, i ∈ e ∧ j ∈ e) →
      (Odd k → x i = x j) ∧ (Even k → |x i| = |x j|)) ∧
    (∀ i j : Fin n, i.val ≥ 1 → j.val ≥ 1 → x i ≠ 0 → x j ≠ 0 →
      (Odd k → x i = x j) ∧ (Even k → |x i| = |x j|))

end Audit.A2916s14
