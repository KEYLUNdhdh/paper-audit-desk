import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2755s6

def IsKPlex3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (P : Finset V) : Prop :=
  ∀ v ∈ P, P.card ≤ (P.filter (fun u => G.Adj v u)).card + k

def TwoHop3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset V :=
  ((G.neighborFinset v).biUnion (fun x => G.neighborFinset x)) \ (insert v (G.neighborFinset v))

def NbSucc3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun w => r v < r w)

def TwoHopSucc3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V → ℕ) (v : V) : Finset V :=
  (TwoHop3 G v).filter (fun w => r v < r w)

def SeedVerts3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V → ℕ) (v : V) : Finset V :=
  insert v (NbSucc3 G r v ∪ TwoHopSucc3 G r v)

def NbSeed3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V → ℕ) (vi u : V) : Finset V :=
  G.neighborFinset u ∩ SeedVerts3 G r vi

def IsDegeneracyOrder3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V → ℕ) : Prop :=
  ∀ v u : V, r v ≤ r u →
    ((G.neighborFinset v).filter (fun w => r v ≤ r w)).card ≤
      ((G.neighborFinset u).filter (fun w => r v ≤ r w)).card

def IsMaxLeaded3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (r : V → ℕ) (vi : V) (P : Finset V) : Prop :=
  IsKPlex3 G k P ∧ vi ∈ P ∧ (∀ w ∈ P, w ≠ vi → r vi < r w) ∧
    ∀ T : Finset V, P ⊂ T → (∀ w ∈ T, r vi ≤ r w) → ¬ IsKPlex3 G k T

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k l : ℕ) (r : V → ℕ) (vi : V) (S : Finset V),
    1 ≤ k →
    2 * k - 1 ≤ l →
    (∀ a b : V, r a = r b → a = b) →
    IsDegeneracyOrder3 G r →
    S ⊆ TwoHopSucc3 G r vi →
    S.card ≤ k - 1 →
    (∀ u ∈ S, ∀ v ∈ S,
      (G.Adj u v ∧
        (NbSeed3 G r vi u ∩ NbSeed3 G r vi v ∩ NbSucc3 G r vi).card <
          l - 2 * k - max (k - 3) 0) ∨
      (¬ G.Adj u v ∧
        (NbSeed3 G r vi u ∩ NbSeed3 G r vi v ∩ NbSucc3 G r vi).card <
          l - 2 * k + 2 - max (k - 3) 0)) →
    ∀ P : Finset V, IsMaxLeaded3 G k r vi P → l ≤ P.card → ¬ (insert vi S ⊆ P)

end Audit.A2755s6
