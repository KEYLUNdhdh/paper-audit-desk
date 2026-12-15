import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s16

structure ClauseLit where
  v : Nat
  pos : Bool

structure Clause where
  lits : List ClauseLit

structure Formula3SAT where
  clauses : List Clause
  nVars : Nat

structure GraphG where
  adj : Nat → Nat → Prop
  dist : Nat → Nat → Nat
  edgeList : List (Nat × Nat)

def edgeDist (G : GraphG) (v : Nat) (e : Nat × Nat) : Nat :=
  min (G.dist v e.1) (G.dist v e.2)

def IsEdgeMetricGenerator (G : GraphG) (S : Finset Nat) : Prop :=
  ∀ e₁ e₂ : Nat × Nat,
    e₁ ∈ G.edgeList →
    e₂ ∈ G.edgeList →
    e₁ ≠ e₂ →
    ∃ v ∈ S, edgeDist G v e₁ ≠ edgeDist G v e₂

def edimEq (G : GraphG) (r : Nat) : Prop :=
  (∃ S : Finset Nat, IsEdgeMetricGenerator G S ∧ S.card = r) ∧
    (∀ S : Finset Nat, IsEdgeMetricGenerator G S → r ≤ S.card)

def Satisfiable (F : Formula3SAT) : Prop :=
  ∃ assignment : Nat → Bool,
    ∀ cl ∈ F.clauses,
      ∃ lit ∈ cl.lits,
        assignment lit.v = lit.pos

structure ReductionData where
  formula : Formula3SAT
  graph : GraphG
  r : Nat

def claim_1 : Prop :=
  ∀ D : ReductionData,
    edimEq D.graph D.r →
      Satisfiable D.formula

end Audit.A3322s16
