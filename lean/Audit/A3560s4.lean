import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s4

def lapV {V : Type} [Fintype V] (c : V -> V -> Nat) (f : V -> Int) (v : V) : Int :=
  ∑ w, (c v w : Int) * (f v - f w)
def lapDiv {V : Type} [Fintype V] (c : V -> V -> Nat) (f : V -> Int) : V -> Int :=
  fun v => lapV c f v
def outdegInt {V : Type} [Fintype V] [DecidableEq V] (c : V -> V -> Nat) (A : Finset V) (v : V) : Int :=
  ∑ w ∈ Finset.univ.filter (fun w => w ∉ A), (c v w : Int)
def cutSize {V : Type} [Fintype V] [DecidableEq V] (c : V -> V -> Nat) (A : Finset V) : Int :=
  ∑ v ∈ A, outdegInt c A v
def charFun {V : Type} [DecidableEq V] (A : Finset V) : V -> Int :=
  fun v => if v ∈ A then 1 else 0
def degDiv {V : Type} [Fintype V] (D : V -> Int) : Int :=
  ∑ v, D v
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c : V -> V -> Nat) (Eqf : (V -> Int) -> Rat) (q : V),
    (∀ u w, c u w = c w u) ->
    (∀ v, c v v = 0) ->
    (∀ A : Finset V, A.Nonempty -> A ≠ Finset.univ -> ∃ v ∈ A, ∃ w, w ∉ A ∧ 0 < c v w) ->
    ((∀ D E f, (∀ v, E v = D v + lapV c f v) ->
      Eqf E = Eqf D + (∑ v, (((D v + E v) * f v : Int) : Rat)) - 2 * (degDiv E : Rat) * (f q : Rat)) ∧
     (∀ D E (A : Finset V), (∀ v, v ∈ A -> v ≠ q) ->
      (∀ v, E v = D v - lapV c (charFun A) v) ->
      Eqf E = Eqf D - (∑ v ∈ A, (((D v + E v) : Int) : Rat)) ∧
      ((∀ v ∈ A, 0 ≤ E v) -> Eqf E ≤ Eqf D - (cutSize c A : Rat))))

end Audit.A3560s4
