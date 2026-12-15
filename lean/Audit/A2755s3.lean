import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2755s3

def IsKPlex1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (P : Finset V) : Prop :=
  ∀ v ∈ P, P.card ≤ (P.filter (fun u => G.Adj v u)).card + k

def TwoHop1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset V :=
  ((G.neighborFinset v).biUnion (fun x => G.neighborFinset x)) \ (insert v (G.neighborFinset v))

def NbSucc1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun w => r v < r w)

def TwoHopSucc1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V → ℕ) (v : V) : Finset V :=
  (TwoHop1 G v).filter (fun w => r v < r w)

def IsLeaded1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (r : V → ℕ) (v : V) (P : Finset V) : Prop :=
  IsKPlex1 G k P ∧ v ∈ P ∧ ∀ u ∈ P, u ≠ v → r v < r u

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (r : V → ℕ) (v : V) (P : Finset V),
    1 ≤ k →
    (∀ a b : V, r a = r b → a = b) →
    IsLeaded1 G k r v P →
    2 * k - 1 ≤ P.card →
    P ⊆ insert v (NbSucc1 G r v ∪ TwoHopSucc1 G r v) ∧
      (P ∩ TwoHopSucc1 G r v).card ≤ k - 1

end Audit.A2755s3
