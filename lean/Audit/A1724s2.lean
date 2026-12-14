import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1724s2

def IsCliqueNumber {V : Type} [Fintype V] (G : SimpleGraph V) (omega : ℕ) : Prop :=
  (∃ s : Finset V, s.card = omega ∧ G.IsClique (s : Set V)) ∧
  ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ omega

def signlessMatrix {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j => if i = j then (G.degree i : ℝ) else if G.Adj i j then 1 else 0

noncomputable def signlessSpectralRadius {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {x : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧ Matrix.mulVec (signlessMatrix G) v = x • v}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n omega : ℕ),
    G.Connected → Fintype.card V = n → IsCliqueNumber G omega → 3 ≤ omega →
    signlessSpectralRadius G ≥
      (2 * (omega : ℝ) - 1 + Real.sqrt (4 * (omega : ℝ) ^ 2 - 12 * (omega : ℝ) + 17)) / 2

end Audit.A1724s2
