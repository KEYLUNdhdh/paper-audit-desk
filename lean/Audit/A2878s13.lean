import Mathlib

set_option autoImplicit false

namespace Audit.A2878s13

noncomputable def edgeCount {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  G.edgeFinset.card

noncomputable def editDist {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V) : ℕ :=
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  letI : DecidableRel H.Adj := Classical.decRel H.Adj
  ((G.edgeFinset \ H.edgeFinset) ∪ (H.edgeFinset \ G.edgeFinset)).card

def completePPartite {V : Type} (K : SimpleGraph V) (p : ℕ) : Prop :=
  ∃ f : V → Fin p, ∀ x y : V, K.Adj x y ↔ x ≠ y ∧ f x ≠ f y

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : ℕ)
    (G H H0 K : SimpleGraph V) (α tn : ℝ),
    0 < α →
    H ≤ G →
    H0 ≤ H →
    completePPartite K p →
    (¬ ∃ f : Fin (p + 1) → V, Function.Injective f ∧
      ∀ i j : Fin (p + 1), i ≠ j → H.Adj (f i) (f j)) →
    (edgeCount G : ℝ) > tn - α * (Fintype.card V : ℝ) ^ 2 →
    (edgeCount H : ℝ) > (edgeCount G : ℝ) - α * (Fintype.card V : ℝ) ^ 2 →
    (edgeCount H : ℝ) > tn - 2 * α * (Fintype.card V : ℝ) ^ 2 →
    (edgeCount H0 : ℝ) > tn - 4 * α * (Fintype.card V : ℝ) ^ 2 →
    (editDist K H : ℝ) < 6 * α * (Fintype.card V : ℝ) ^ 2 →
    (editDist K G : ℝ) ≤ 7 * α * (Fintype.card V : ℝ) ^ 2 ∧
    editDist H G = edgeCount G - edgeCount H ∧
    editDist K G ≤ editDist K H + editDist H G

end Audit.A2878s13
