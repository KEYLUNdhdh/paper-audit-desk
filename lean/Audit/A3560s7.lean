import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s7

def lapV {V : Type} [Fintype V] (c : V -> V -> Nat) (f : V -> Int) (v : V) : Int :=
  ∑ w, (c v w : Int) * (f v - f w)
def linEq {V : Type} [Fintype V] (c : V -> V -> Nat) (D1 D2 : V -> Int) : Prop :=
  ∃ f : V -> Int, ∀ v, D1 v - D2 v = lapV c f v
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c : V -> V -> Nat) (D : V -> Int) (q : V),
    (∀ u w, c u w = c w u) ->
    (∀ v, c v v = 0) ->
    (∀ A : Finset V, A.Nonempty -> A ≠ Finset.univ -> ∃ v ∈ A, ∃ w, w ∉ A ∧ 0 < c v w) ->
    ∃ E : V -> Int, linEq c E D ∧ ∀ v, v ≠ q -> 0 ≤ E v

end Audit.A3560s7
