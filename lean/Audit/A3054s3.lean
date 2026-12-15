import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s3

def graphHasEH {V : Type} [Fintype V] (H : SimpleGraph V) : Prop :=
  ∃ δ : ℝ, δ > 0 ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
    (∀ X : Finset W, ¬ Nonempty (H ≃g G.induce (X : Set W))) →
    ((∃ s : Finset W, G.IsClique s ∧ (Fintype.card W : ℝ) ^ δ ≤ (s.card : ℝ)) ∨
     (∃ s : Finset W, G.IsIndepSet s ∧ (Fintype.card W : ℝ) ^ δ ≤ (s.card : ℝ)))

def obtainedBySubstitution {V1 V2 V : Type} (H1 : SimpleGraph V1) (H2 : SimpleGraph V2)
    (H : SimpleGraph V) : Prop :=
  ∃ (f1 : V1 → V) (f2 : V2 → V) (v : V1),
    Function.Injective f1 ∧ Function.Injective f2 ∧
    (∀ x : V1, ∀ y : V2, f1 x ≠ f2 y) ∧
    (∀ w : V, (∃ x : V1, x ≠ v ∧ f1 x = w) ∨ (∃ y : V2, f2 y = w)) ∧
    (∀ y y' : V2, H.Adj (f2 y) (f2 y') ↔ H2.Adj y y') ∧
    (∀ x x' : V1, x ≠ v → x' ≠ v → (H.Adj (f1 x) (f1 x') ↔ H1.Adj x x')) ∧
    (∀ x : V1, ∀ y : V2, x ≠ v → (H.Adj (f1 x) (f2 y) ↔ H1.Adj x v))

def claim_1 : Prop :=
  ∀ (V1 V2 V : Type) [Fintype V1] [Fintype V2] [Fintype V]
    (H1 : SimpleGraph V1) (H2 : SimpleGraph V2) (H : SimpleGraph V),
    graphHasEH H1 → graphHasEH H2 → 2 ≤ Fintype.card V1 → 2 ≤ Fintype.card V2 →
    obtainedBySubstitution H1 H2 H → graphHasEH H

end Audit.A3054s3
