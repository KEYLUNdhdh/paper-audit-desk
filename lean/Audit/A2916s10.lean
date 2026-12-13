import Mathlib

set_option autoImplicit false

namespace Audit.A2916s10

def degFin {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter fun e => i ∈ e).card
def isCoredVertexFin {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : Prop :=
  degFin E i = 1
def isIntersectionalVertexFin {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : Prop :=
  1 < degFin E i
def isKUniformFin {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, e.card = k
def isCoredHypergraphFin {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, ∃ i ∈ e, degFin E i = 1
def isPowerHypergraphFin {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  isCoredHypergraphFin E ∧ ∀ e ∈ E, ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧
    isIntersectionalVertexFin E a ∧ isIntersectionalVertexFin E b ∧
    ∀ v ∈ e, isIntersectionalVertexFin E v → v = a ∨ v = b
def lapActionFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (degFin E i : ℝ) * (x i) ^ (k - 1) - ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s
def HEigenpairFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i, lam * (x i) ^ (k - 1) = lapActionFin k E x i
def claim_1 : Prop :=
  ∀ (n k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ),
    3 ≤ k → k ≤ n → E.Nonempty → Odd k → isKUniformFin k E → isPowerHypergraphFin E →
    HEigenpairFin k E lam x → 1 < lam →
    ∀ e ∈ E,
      (∀ (i s : Fin n), i ∈ e → isIntersectionalVertexFin E i →
        (∀ v ∈ e, isIntersectionalVertexFin E v → v = i) →
        s ∈ e → isCoredVertexFin E s → x s ≠ 0 → x i * x s < 0) ∧
      (∀ (i j s : Fin n), i ∈ e → j ∈ e → i ≠ j →
        isIntersectionalVertexFin E i → isIntersectionalVertexFin E j →
        (∀ v ∈ e, isIntersectionalVertexFin E v → v = i ∨ v = j) →
        s ∈ e → isCoredVertexFin E s → x s ≠ 0 → x i * x j < 0)

end Audit.A2916s10
