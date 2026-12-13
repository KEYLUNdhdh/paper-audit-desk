import Mathlib

set_option autoImplicit false

namespace Audit.A2565s11

def LitHolds {α : Type} (a : α → Bool) (l : α × Bool) : Prop :=
  a l.1 = l.2

def CubeHolds {α : Type} (a : α → Bool) (c : Finset (α × Bool)) : Prop :=
  ∀ l ∈ c, LitHolds a l

def DisjunctionHolds {α : Type} (cubes : Finset (Finset (α × Bool))) (a : α → Bool) : Prop :=
  ∃ c ∈ cubes, CubeHolds a c

def IsTautologyOfCubes {α : Type} (cubes : Finset (Finset (α × Bool))) : Prop :=
  ∀ a, DisjunctionHolds cubes a

def IsValidCubePartitioning {α : Type} (cubes : Finset (Finset (α × Bool))) : Prop :=
  ∀ a, DisjunctionHolds cubes a

def NegatedDisjunctionSatisfiable {α : Type} (cubes : Finset (Finset (α × Bool))) : Prop :=
  ∃ a, ¬ DisjunctionHolds cubes a

def claim_1 : Prop :=
  ∀ (α : Type) (cubes : Finset (Finset (α × Bool)))
    (refutes : ((α → Bool) → Prop) → Prop)
    (supportsProofLogging : (((α → Bool) → Prop) → Prop) → Prop),
    (∀ f : (α → Bool) → Prop, refutes f → ¬ ∃ a, f a) →
    supportsProofLogging refutes →
    (IsValidCubePartitioning cubes ↔ IsTautologyOfCubes cubes) ∧
    (¬ NegatedDisjunctionSatisfiable cubes ↔ IsTautologyOfCubes cubes) ∧
    (refutes (fun a => ¬ DisjunctionHolds cubes a) → IsTautologyOfCubes cubes)

end Audit.A2565s11
