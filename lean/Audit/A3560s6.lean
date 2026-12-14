import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s6

def lapR {V : Type} [Fintype V] (c : V -> V -> Nat) (f : V -> Rat) (v : V) : Rat :=
  ∑ w, (c v w : Rat) * (f v - f w)
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c : V -> V -> Nat) (q : V)
    (gq : V -> Rat) (j : V -> V -> Rat) (bq : (V -> Int) -> Rat),
    (∀ u w, c u w = c w u) ->
    (∀ v, c v v = 0) ->
    (∀ A : Finset V, A.Nonempty -> A ≠ Finset.univ -> ∃ v ∈ A, ∃ w, w ∉ A ∧ 0 < c v w) ->
    (∀ v, lapR c gq v = 1 - (if v = q then (Fintype.card V : Rat) else 0)) ->
    gq q = 0 ->
    (∀ g : V -> Rat, (∀ v, lapR c g v = 1 - (if v = q then (Fintype.card V : Rat) else 0)) ->
      g q = 0 -> g = gq) ->
    ((∀ v, gq v = ∑ p, j p v) ∧
     (∀ D : V -> Int, bq D = (∑ v, gq v * (D v : Rat)) ∧
       bq D = (∑ v, ∑ p, j p v * (D v : Rat)) ∧
       ((∀ v, v ≠ q -> 0 ≤ D v) -> 0 ≤ bq D)))

end Audit.A3560s6
