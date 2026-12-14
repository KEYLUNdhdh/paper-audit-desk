import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s13

def lapV {V : Type} [Fintype V] (c : V -> V -> Nat) (f : V -> Int) (v : V) : Int :=
  ∑ w, (c v w : Int) * (f v - f w)
def degV {V : Type} [Fintype V] (c : V -> V -> Nat) (v : V) : Int :=
  ∑ w, (c v w : Int)
def matVec {V : Type} [Fintype V] (M : V -> V -> Rat) (x : V -> Rat) : V -> Rat :=
  fun v => ∑ w, M v w * x w
def intVec {V : Type} (D : V -> Int) : V -> Rat :=
  fun v => (D v : Rat)
def floorVec {V : Type} (x : V -> Rat) : V -> Rat :=
  fun v => ((⌊x v⌋ : Int) : Rat)
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c : V -> V -> Nat) (Q L : V -> V -> Rat)
    (q : V) (D Dp : V -> Int),
    (∀ u w, c u w = c w u) ->
    (∀ v, c v v = 0) ->
    (∀ A : Finset V, A.Nonempty -> A ≠ Finset.univ -> ∃ v ∈ A, ∃ w, w ∉ A ∧ 0 < c v w) ->
    (∀ v, (Dp v : Rat) = intVec D v - matVec Q (floorVec (matVec L (intVec D))) v) ->
    ∀ v, v ≠ q -> |Dp v| < degV c v

end Audit.A3560s13
