import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s8

noncomputable def lam1 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup (spectrum ℝ (G.adjMatrix ℝ))

def IsRNet {V : Type} (G : SimpleGraph V) (r : ℕ) (S : Set V) : Prop :=
  ∀ v : V, ∃ u : V, u ∈ S ∧ G.edist v u ≤ (r : ℕ∞)

def claim_1 : Prop :=
  ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (r : ℕ) (S : Set V),
    0 < r → IsRNet G r S → Nonempty W →
    Nonempty (SimpleGraph.Iso H (G.induce Sᶜ)) →
    (lam1 H) ^ (2 * r) ≤ (lam1 G) ^ (2 * r) - 1

end Audit.A3522s8
