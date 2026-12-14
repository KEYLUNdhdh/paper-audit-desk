import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s9

def lapV {V : Type} [Fintype V] (c : V -> V -> Nat) (f : V -> Int) (v : V) : Int :=
  ∑ w, (c v w : Int) * (f v - f w)
def outdegInt {V : Type} [Fintype V] [DecidableEq V] (c : V -> V -> Nat) (A : Finset V) (v : V) : Int :=
  ∑ w ∈ Finset.univ.filter (fun w => w ∉ A), (c v w : Int)
def isRed {V : Type} [Fintype V] [DecidableEq V] (c : V -> V -> Nat) (q : V) (D : V -> Int) : Prop :=
  (∀ v, v ≠ q -> 0 ≤ D v) ∧
  (∀ A : Finset V, A.Nonempty -> (∀ v ∈ A, v ≠ q) -> ∃ v ∈ A, D v < outdegInt c A v)
def linEq {V : Type} [Fintype V] (c : V -> V -> Nat) (D1 D2 : V -> Int) : Prop :=
  ∃ f : V -> Int, ∀ v, D1 v - D2 v = lapV c f v
def inDQ {V : Type} [Fintype V] (c : V -> V -> Nat) (q : V) (D E : V -> Int) : Prop :=
  linEq c E D ∧ ∀ v, v ≠ q -> 0 ≤ E v
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c : V -> V -> Nat) (Eqf : (V -> Int) -> Rat)
    (q : V) (D : V -> Int),
    (∀ u w, c u w = c w u) ->
    (∀ v, c v v = 0) ->
    (∀ A : Finset V, A.Nonempty -> A ≠ Finset.univ -> ∃ v ∈ A, ∃ w, w ∉ A ∧ 0 < c v w) ->
    (isRed c q D ↔ inDQ c q D D ∧ ∀ Dp : V -> Int, Dp ≠ D -> inDQ c q D Dp -> Eqf D < Eqf Dp)

end Audit.A3560s9
