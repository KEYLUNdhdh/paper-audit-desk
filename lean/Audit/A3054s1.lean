import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s1

noncomputable def graphOmega {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ s : Finset V, G.IsClique s ∧ s.card = k}

noncomputable def graphAlpha {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  graphOmega Gᶜ

noncomputable def graphChi {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | G.Colorable n}

def graphPerfect {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ X : Finset V, graphChi (G.induce (X : Set V)) = graphOmega (G.induce (X : Set V))

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), graphPerfect G →
    ((graphOmega G : ℝ) ≥ Real.sqrt (Fintype.card V : ℝ) ∨
     (graphAlpha G : ℝ) ≥ Real.sqrt (Fintype.card V : ℝ))

end Audit.A3054s1
