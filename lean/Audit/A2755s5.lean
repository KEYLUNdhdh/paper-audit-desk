import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2755s5

def IsKPlex2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (P : Finset V) : Prop :=
  ∀ v ∈ P, P.card ≤ (P.filter (fun u => G.Adj v u)).card + k

def IsMaxKPlex2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (P : Finset V) : Prop :=
  IsKPlex2 G k P ∧ ∀ u : V, u ∉ P → ¬ IsKPlex2 G k (insert u P)

def TwoHop2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset V :=
  ((G.neighborFinset v).biUnion (fun x => G.neighborFinset x)) \ (insert v (G.neighborFinset v))

def NbSucc2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun w => r v < r w)

def TwoHopSucc2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V → ℕ) (v : V) : Finset V :=
  (TwoHop2 G v).filter (fun w => r v < r w)

def SeedVerts2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V → ℕ) (v : V) : Finset V :=
  insert v (NbSucc2 G r v ∪ TwoHopSucc2 G r v)

def IsDegeneracyOrder2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V → ℕ) : Prop :=
  ∀ v u : V, r v ≤ r u →
    ((G.neighborFinset v).filter (fun w => r v ≤ r w)).card ≤
      ((G.neighborFinset u).filter (fun w => r v ≤ r w)).card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k l : ℕ) (r : V → ℕ) (vi u : V),
    1 ≤ k →
    2 * k - 1 ≤ l →
    (∀ a b : V, r a = r b → a = b) →
    IsDegeneracyOrder2 G r →
    u ∈ SeedVerts2 G r vi →
    ((u ∈ NbSucc2 G r vi ∧
        (G.neighborFinset u ∩ G.neighborFinset vi ∩ SeedVerts2 G r vi).card < l - 2 * k) ∨
      (u ∈ TwoHopSucc2 G r vi ∧
        (G.neighborFinset u ∩ G.neighborFinset vi ∩ SeedVerts2 G r vi).card < l - 2 * k + 2)) →
    ∀ P : Finset V, IsMaxKPlex2 G k P → l ≤ P.card → vi ∈ P →
      (∀ w ∈ P, w ≠ vi → r vi < r w) → u ∉ P

end Audit.A2755s5
