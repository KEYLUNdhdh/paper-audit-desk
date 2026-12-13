import Mathlib

set_option autoImplicit false

namespace Audit.A2916s16

def degFin {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter fun e => i ∈ e).card
def isKUniformFin {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, e.card = k
def isHyperstarFin (k d n : ℕ) (E : Finset (Finset (Fin n))) (h : Fin n) : Prop :=
  E.card = d ∧ isKUniformFin k E ∧ (∀ e ∈ E, h ∈ e) ∧ degFin E h = d ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v ∈ e₁ ∩ e₂, v = h) ∧
  (∀ v : Fin n, v ≠ h → degFin E v = 1)
def lapActionFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (degFin E i : ℝ) * (x i) ^ (k - 1) - ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s
def HEigenpairFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i, lam * (x i) ^ (k - 1) = lapActionFin k E x i
def HEigenvalueFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  ∃ x, HEigenpairFin k E lam x
def frValue (k d r : ℕ) (lam : ℝ) : ℝ :=
  (lam - d) * (1 - lam) ^ (k - 1) + r
def claim_1 : Prop :=
  ∀ (n k d : ℕ) (E : Finset (Finset (Fin n))) (h : Fin n) (hn : 0 < n),
    h = ⟨0, hn⟩ → Even k → 4 ≤ k → k ≤ n → 2 ≤ d → E.Nonempty →
    isHyperstarFin k d n E h →
    (∀ lam : ℝ, lam ≠ 1 →
      (HEigenvalueFin k E lam ↔ ∃ r : ℕ, r ≤ d ∧ frValue k d r lam = 0)) ∧
    (∀ (r : ℕ) (lam : ℝ), r ≤ d → lam ≠ 1 → frValue k d r lam = 0 →
      ∃ x : Fin n → ℝ, HEigenpairFin k E lam x ∧ x h = 1 - lam ∧
        ∃ S : Finset (Finset (Fin n)), S ⊆ E ∧ S.card = r ∧
          (∀ e ∈ S, ∀ s ∈ e.erase h, x s = 1 ∨ x s = -1) ∧
          (∀ e ∈ S, Even ((e.erase h).filter fun s => x s = -1).card) ∧
          (∀ v : Fin n, v ≠ h → (∀ e ∈ S, v ∉ e) → x v = 0))

end Audit.A2916s16
