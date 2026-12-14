import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s16

open Classical in
noncomputable def indPoly (V : Type*) [Fintype V] [DecidableEq V] (Adj : V → V → Prop) (lam : ℝ) : ℝ :=
  ∑ I : Finset V, if (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ Adj a b) then lam ^ I.card else 0

def scaledAdj {W : Type*} (AdjW : W → W → Prop) (t : ℕ) : (Fin t × W) → (Fin t × W) → Prop :=
  fun x y => x.1 = y.1 ∧ AdjW x.2 y.2

def kddAdj (d : ℕ) : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → Prop :=
  fun x y => match x, y with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False

def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = N →
    (∀ v : V, G.degree v = d) →
    G.Colorable 2 →
    ∀ lam : ℝ, 0 ≤ lam →
      indPoly (Fin d × V) (scaledAdj (fun a b => G.Adj a b) d) lam ≤
        indPoly (Fin (N / 2) × (Fin d ⊕ Fin d)) (scaledAdj (kddAdj d) (N / 2)) lam

end Audit.A3613s16
