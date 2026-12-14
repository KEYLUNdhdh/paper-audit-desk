import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s13

noncomputable def Kdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun a b => ∃ i j, a = Sum.inl i ∧ b = Sum.inr j)

noncomputable def indCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {s : Finset V // ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b}

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (N d : ℕ),
    Fintype.card V = N →
    (∀ v : V, Nat.card (G.neighborSet v) = d) →
    (indCount G : ℝ) ≤ (indCount (Kdd d) : ℝ) ^ ((N : ℝ) / (2 * (d : ℝ))) ∧
    (indCount (Kdd d) : ℝ) ^ ((N : ℝ) / (2 * (d : ℝ))) =
      ((2 : ℝ) ^ (d + 1) - 1) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s13
