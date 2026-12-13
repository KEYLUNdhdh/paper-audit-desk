import Mathlib

set_option autoImplicit false

namespace Audit.A2573s11

def CubeSatisfied {α : Type} (τ : α → Bool) (cube : Finset (α × Bool)) : Prop :=
  ∀ l ∈ cube, τ l.1 = l.2

def DisjunctionHolds {α : Type} (τ : α → Bool) (cubes : Finset (Finset (α × Bool))) : Prop :=
  ∃ c ∈ cubes, CubeSatisfied τ c

def IsTautology {α : Type} (cubes : Finset (Finset (α × Bool))) : Prop :=
  ∀ τ : α → Bool, DisjunctionHolds τ cubes

def IsValidPartitioning {α : Type} (cubes : Finset (Finset (α × Bool))) : Prop :=
  ∀ τ : α → Bool, DisjunctionHolds τ cubes

def claim_1 : Prop :=
  ∀ (α : Type) (cubes : Finset (Finset (α × Bool)))
    (refutes : ((α → Bool) → Prop) → Prop)
    (supportsProofLogging : Prop)
    (sound_of_logging : supportsProofLogging → ∀ P : (α → Bool) → Prop, refutes P → ¬ ∃ τ, P τ),
    (IsValidPartitioning cubes ↔ IsTautology cubes) ∧
    (supportsProofLogging → refutes (fun τ => ¬ DisjunctionHolds τ cubes) → IsTautology cubes)

end Audit.A2573s11
