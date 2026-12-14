import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3513s7

def kk (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (i : Nat) : Nat :=
  ((G.neighborFinset v).filter (fun u => G.degree u = i)).card

def closedNbhd (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

def nbhd2 (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun z => z ∉ G.neighborFinset v ∧ z ≠ v ∧ ∃ u ∈ G.neighborFinset v, G.Adj u z)

def ff (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Nat :=
  (((closedNbhd V G v) ×ˢ (nbhd2 V G v)).filter (fun p => G.Adj p.1 p.2)).card

def qq (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Nat :=
  ((nbhd2 V G v).filter (fun z => G.degree z < 6)).card

def innerDeg (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) : Nat :=
  ((G.neighborFinset u) ∩ (G.neighborFinset v)).card

def sval (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Int :=
  (ff V G v : Int) + ((ff V G v : Int) - ((nbhd2 V G v).card : Int)) + (qq V G v : Int)

def isLineGraph4Regular (V : Type) (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    (∀ w : W, (H.neighborSet w).ncard = 4) ∧
    ∃ e : V ≃ H.edgeSet,
      ∀ a b : V, G.Adj a b ↔ a ≠ b ∧ ∃ w : W, w ∈ (e a).1 ∧ w ∈ (e b).1

def claim_1 : Prop :=
  ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    (∀ v : V, G.degree v ≤ 6) →
    (∀ v : V, 3 ≤ G.degree v) →
    (∀ v : V, G.degree v = 6 → ∀ u ∈ G.neighborFinset v, innerDeg V G v u ≤ 2) →
    ¬ isLineGraph4Regular V G →
    ∃ v : V, G.degree v = 6 ∧
      ((1 ≤ kk V G v 3 ∨ kk V G v 6 ≤ 3) ∨
       (kk V G v 6 = 4 ∧ kk V G v 5 ≤ 1) ∨
       (kk V G v 6 = 4 ∧ kk V G v 5 = 2 ∧ 17 ≤ sval V G v) ∨
       (kk V G v 6 = 5 ∧ kk V G v 4 = 1 ∧ 18 ≤ sval V G v) ∨
       (kk V G v 6 = 5 ∧ kk V G v 5 = 1 ∧ 19 ≤ sval V G v) ∨
       (kk V G v 6 = 6 ∧ 22 ≤ sval V G v))

end Audit.A3513s7
