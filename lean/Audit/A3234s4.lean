import Mathlib

set_option autoImplicit false

namespace Audit.A3234s4

open Classical
noncomputable def IndepPred {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b
noncomputable def ikCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun I : Finset V => IndepPred G I ∧ I.card = k)).card
noncomputable def MatchingPred {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ H, e ∈ G.edgeFinset) ∧ ∀ v : V, (H.filter (fun e => v ∈ e)).card ≤ 1
noncomputable def mkCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun H : Finset (Sym2 V) => MatchingPred G H ∧ H.card = k)).card
def sideB {d : ℕ} (s : Fin d ⊕ Fin d) : Bool :=
  match s with
  | Sum.inl _ => true
  | Sum.inr _ => false
def IsUnionKdd (d n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ m : ℕ, ∃ e : Fin n ≃ (Fin m × (Fin d ⊕ Fin d)), ∀ a b : Fin n,
    (G.Adj a b ↔ ((e a).1 = (e b).1 ∧ sideB (e a).2 ≠ sideB (e b).2))
def claim_1 : Prop :=
  ∀ (d n k : ℕ) (G H : SimpleGraph (Fin n)), 0 < d → 0 < n → (2 * d) ∣ n →
    (∀ v : Fin n, G.degree v = d) → IsUnionKdd d n H →
    (ikCount G k : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * (ikCount H k : ℝ) ∧
    (mkCount G k : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * (mkCount H k : ℝ)

end Audit.A3234s4
