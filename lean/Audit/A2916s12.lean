import Mathlib

set_option autoImplicit false

namespace Audit.A2916s12

def degFin {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter fun e => i ∈ e).card
def isKUniformFin {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, e.card = k
def isHyperpathFin (k r n : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  n = r * (k - 1) + 1 ∧ E.card = r ∧ isKUniformFin k E ∧
  ∃ I : Finset (Fin n), I.card = r - 1 ∧
    (∀ i ∈ I, degFin E i = 2) ∧ (∀ i ∉ I, degFin E i = 1) ∧
    ∀ e ∈ E, ∃ a ∈ e, a ∈ I ∧ ∀ v ∈ e, v ∈ I → v = a ∨ ∃ b ∈ e, b ∈ I ∧ b ≠ a ∧ v = b
def lapActionFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (degFin E i : ℝ) * (x i) ^ (k - 1) - ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s
def HEigenpairFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i, lam * (x i) ^ (k - 1) = lapActionFin k E x i
def HEigenvalueFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  ∃ x, HEigenpairFin k E lam x
def isLargestHEigenvalueFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (mu : ℝ) : Prop :=
  HEigenvalueFin k E mu ∧ ∀ lam, HEigenvalueFin k E lam → lam ≤ mu
def claim_1 : Prop :=
  ∀ (n k r : ℕ) (E : Finset (Finset (Fin n))), 3 ≤ k → k ≤ n → E.Nonempty →
    Odd k → 3 ≤ r → isHyperpathFin k r n E →
    ∀ mu : ℝ, isLargestHEigenvalueFin k E mu ↔ mu = 2

end Audit.A2916s12
