import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s2

def lapV {V : Type} [Fintype V] (c : V -> V -> Nat) (f : V -> Int) (v : V) : Int :=
  ∑ w, (c v w : Int) * (f v - f w)
def outdegInt {V : Type} [Fintype V] [DecidableEq V] (c : V -> V -> Nat) (A : Finset V) (v : V) : Int :=
  ∑ w ∈ Finset.univ.filter (fun w => w ∉ A), (c v w : Int)
def amaxF {V : Type} [Fintype V] [DecidableEq V] (f : V -> Int) : Finset V :=
  Finset.univ.filter (fun v => ∀ u, f u ≤ f v)
def aminF {V : Type} [Fintype V] [DecidableEq V] (f : V -> Int) : Finset V :=
  Finset.univ.filter (fun v => ∀ u, f v ≤ f u)
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c : V -> V -> Nat) (f : V -> Int),
    (∀ u w, c u w = c w u) ->
    (∀ v, c v v = 0) ->
    (∀ A : Finset V, A.Nonempty -> A ≠ Finset.univ -> ∃ v ∈ A, ∃ w, w ∉ A ∧ 0 < c v w) ->
    (∀ v ∈ amaxF f, outdegInt c (amaxF f) v ≤ lapV c f v) ∧
    (∀ v ∈ aminF f, lapV c f v ≤ - outdegInt c (aminF f) v)

end Audit.A3560s2
