import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s11

def ip {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (x y : W) : ℝ :=
  @inner ℝ W _ x y

def Cset {V : Type} (G : SimpleGraph V) (X A : Set V) : Set V :=
  {w | w ∉ X ∧ (∀ a ∈ A, G.Adj w a) ∧ (∀ x ∈ X, x ∉ A → ¬ G.Adj w x)}

def claim_1 : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 →
    ∃ M1 M2 : ℕ, 0 < M1 ∧ 0 < M2 ∧
      ∀ (V : Type) [Fintype V] (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
        (v : V → W) (G : SimpleGraph V),
        (∀ i, ‖v i‖ = 1) →
        (∀ i j, i ≠ j → ip (v i) (v j) = a ∨ ip (v i) (v j) = -a) →
        (∀ i j, G.Adj i j ↔ ip (v i) (v j) = -a) →
        ∀ X : Set V,
          (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ G.Adj x y) →
          M1 ≤ X.ncard →
          (∀ w ∈ Cset G X ∅,
            Set.ncard {y | y ∈ Cset G X ∅ ∧ G.Adj w y} ≤ Nat.ceil (((1 - a) / (2 * a)) ^ 2)) ∧
          (∀ Y : Set V, Y.Nonempty → Y ⊂ X → (Cset G X Y).ncard ≤ M2)

end Audit.A3522s11
