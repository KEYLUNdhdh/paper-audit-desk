import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s7

noncomputable def specRad {V : Type} [Fintype V] [DecidableEq V]
    (Adj : V → V → Prop) [DecidableRel Adj] : ℝ :=
  let A : Matrix V V ℝ := Matrix.of fun u v => if Adj u v then (1 : ℝ) else 0
  if h : Matrix.IsHermitian A then ⨆ i, h.eigenvalues i else 0

def claim_1 : Prop :=
  ∀ (n r : ℕ) {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (Adj : V → V → Prop) [DecidableRel Adj],
  (∀ s : Finset V, s.card = r + 1 → ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ Adj u v) →
  specRad Adj ≤ (1 - 1 / (r : ℝ)) * (n : ℝ)

end Audit.A3649s7
