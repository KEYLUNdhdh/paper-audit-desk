import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s1

structure GraphData (V : Type*) [Fintype V] [DecidableEq V] where
  adj : V → V → ℕ
  adj_symm : ∀ u v, adj u v = adj v u
  adj_loop : ∀ v, adj v v = 0
  connected : ∀ u v : V, Relation.ReflTransGen (fun x y => adj x y > 0) u v

noncomputable def laplacianMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : GraphData V) :
    Matrix V V ℚ :=
  fun i j =>
    if i = j then
      (Finset.univ.sum (fun k => (G.adj i k : ℚ)))
    else
      - (G.adj i j : ℚ)

def isGeneralizedInverse {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℚ) (L : Matrix V V ℚ) : Prop :=
  Q * L * Q = Q

def deg {V : Type*} [Fintype V] (D : V → ℤ) : ℤ :=
  Finset.univ.sum (fun v => D v)

def Div0 (V : Type*) [Fintype V] : Type _ :=
  { D : V → ℤ // deg D = 0 }

noncomputable def energyPairing {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℚ) (D1 D2 : Div0 V) : ℚ :=
  Finset.univ.sum (fun i =>
    Finset.univ.sum (fun j =>
      (D1.val i : ℚ) * L i j * (D2.val j : ℚ)))

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : GraphData V)
    (L : Matrix V V ℚ) (hL : isGeneralizedInverse (laplacianMatrix G) L),
    (∀ (D : Div0 V), energyPairing L D D ≥ 0) ∧
    (∀ (D : Div0 V), energyPairing L D D = 0 ↔ D.val = 0)

end Audit.A3560s1
