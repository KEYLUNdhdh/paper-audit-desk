import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s4

noncomputable def graphOmega {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ s : Finset V, G.IsClique s ∧ s.card = k}

noncomputable def graphChi {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | G.Colorable n}

def graphPerfect {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ X : Finset V, graphChi (G.induce (X : Set V)) = graphOmega (G.induce (X : Set V))

def goodFunction {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ f v ∧ f v ≤ 1) ∧
  ∀ X : Finset V, graphPerfect (G.induce (X : Set V)) →
    ∑ v : (X : Set V), f v.val ≤ 1

def graphNarrow {V : Type} [Fintype V] (α : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ f : V → ℝ, goodFunction G f → ∑ v : V, (f v) ^ α ≤ 1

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
  ∀ (α : ℝ) (V1 V2 V : Type) [Fintype V1] [Fintype V2] [Fintype V]
    (H1 : SimpleGraph V1) (H2 : SimpleGraph V2) (H : SimpleGraph V),
    α ≥ 1 → graphNarrow α H1 → graphNarrow α H2 →
    2 ≤ Fintype.card V1 → 2 ≤ Fintype.card V2 →
    obtainedBySubstitution H1 H2 H → graphNarrow α H

end Audit.A3054s4
