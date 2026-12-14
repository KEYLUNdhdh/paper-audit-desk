import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s5

def lapV {V : Type} [Fintype V] (c : V -> V -> Nat) (f : V -> Int) (v : V) : Int :=
  ∑ w, (c v w : Int) * (f v - f w)
def charFun {V : Type} [DecidableEq V] (A : Finset V) : V -> Int :=
  fun v => if v ∈ A then 1 else 0
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c : V -> V -> Nat) (bq : (V -> Int) -> Rat)
    (q : V) (Eqf : (V -> Int) -> Rat),
    (∀ u w, c u w = c w u) ->
    (∀ v, c v v = 0) ->
    (∀ A : Finset V, A.Nonempty -> A ≠ Finset.univ -> ∃ v ∈ A, ∃ w, w ∉ A ∧ 0 < c v w) ->
    ((∀ D E f, (∀ v, E v = D v + lapV c f v) ->
      bq E = bq D + (∑ v, (((f v - f q : Int)) : Rat))) ∧
     (∀ D E (A : Finset V), (∀ v, v ∈ A -> v ≠ q) ->
      (∀ v, E v = D v - lapV c (charFun A) v) ->
      bq E = bq D - (A.card : Rat)))

end Audit.A3560s5
