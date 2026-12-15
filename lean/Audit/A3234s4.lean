import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s4

noncomputable def indCount {V : Type} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card { s : Finset V // s.card = k ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b }

noncomputable def matchCount {V : Type} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card { t : Finset (Sym2 V) // t.card = k ∧ (∀ e ∈ t, e ∈ G.edgeSet) ∧ (∀ e ∈ t, ∀ f ∈ t, e ≠ f → ∀ x : V, x ∈ e → x ∉ f) }

def hGraph (d n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => x.1 / (2 * d) = y.1 / (2 * d) ∧ ((x.1 % (2 * d) < d) ≠ (y.1 % (2 * d) < d))

def claim_1 : Prop :=
  ∀ (d n k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v = d) →
    Fintype.card V = n →
    2 * d ∣ n →
    (indCount G k : ℝ) ≤ 2 * Real.sqrt n * (indCount (hGraph d n) k : ℝ) ∧
    (matchCount G k : ℝ) ≤ 2 * Real.sqrt n * (matchCount (hGraph d n) k : ℝ)

end Audit.A3234s4
