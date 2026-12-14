import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s17

open Classical
noncomputable def iCount {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun A : Finset V => ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)).card
def IsReg {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, Fintype.card {w // G.Adj v w} = d
def claim_1 : Prop :=
  ∃ ε : ℕ → ℝ,
    Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ (d N : ℕ) (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V),
      Fintype.card V = N → IsReg G d →
      (iCount G : ℝ) ≤ (2 : ℝ) ^ (((1 / 2 + ε d) * (N : ℝ)))

end Audit.A3613s17
