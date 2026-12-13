import Mathlib

set_option autoImplicit false

namespace Audit.A2916s1

def degFin {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter fun e => i ∈ e).card
def isCoredVertexFin {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : Prop :=
  degFin E i = 1
def isKUniformFin {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, e.card = k
def isCoredHypergraphFin {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ E, ∃ i ∈ e, degFin E i = 1
def lapActionFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (degFin E i : ℝ) * (x i) ^ (k - 1) - ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s
def HEigenpairFin (k : ℕ) {n : ℕ} (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i, lam * (x i) ^ (k - 1) = lapActionFin k E x i
def claim_1 : Prop :=
  ∀ (n k : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ),
    3 ≤ k → k ≤ n → E.Nonempty → isKUniformFin k E → isCoredHypergraphFin E →
    HEigenpairFin k E lam x → lam ≠ 1 →
    ∀ (i j : Fin n) (e : Finset (Fin n)), e ∈ E → i ∈ e → j ∈ e →
      isCoredVertexFin E i → isCoredVertexFin E j →
      |x i| = |x j| ∧ (Odd k → x i = x j)

end Audit.A2916s1
