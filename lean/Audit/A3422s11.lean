import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s11

def Operation (D : Type) : Type :=
  Σ n : ℕ, (Fin n → D) → D

def IsProjection {D : Type} (op : Operation D) : Prop :=
  ∃ (n : ℕ) (i : Fin n), op = ⟨n, fun v => v i⟩

def OperationComposition {D : Type} {n m : ℕ} (f : (Fin m → D) → D) (g : Fin m → (Fin n → D) → D) : (Fin n → D) → D :=
  fun v => f (fun j => g j v)

def IsClone {D : Type} (C : Set (Operation D)) : Prop :=
  (∀ op, IsProjection op → op ∈ C) ∧
  (∀ (n m : ℕ) (f : (Fin m → D) → D) (g : Fin m → (Fin n → D) → D),
    ⟨m, f⟩ ∈ C → (∀ j, ⟨n, g j⟩ ∈ C) → ⟨n, OperationComposition f g⟩ ∈ C)

def IsClosedClone {D : Type} (C : Set (Operation D)) : Prop :=
  IsClone C ∧
  ∀ (n : ℕ) (f : (Fin n → D) → D),
    (∀ (F : Finset (Fin n → D)), ∃ (g : (Fin n → D) → D), ⟨n, g⟩ ∈ C ∧ ∀ v ∈ F, g v = f v) →
    ⟨n, f⟩ ∈ C

def IsMinimalClosedCloneAbove {D : Type} (C D_clone : Set (Operation D)) : Prop :=
  IsClosedClone D_clone ∧
  C ⊂ D_clone ∧
  ∀ E : Set (Operation D), IsClosedClone E → C ⊂ E → E ⊆ D_clone → E = D_clone

structure RelationalSignature where
  RelationSymbols : Type
  arity : RelationSymbols → ℕ

structure RelationalStructure (L : RelationalSignature) (D : Type) where
  rel : ∀ s : L.RelationSymbols, Set (Fin (L.arity s) → D)

def IsFiniteRelationalSignature (L : RelationalSignature) : Prop :=
  Finite L.RelationSymbols

def Preserves {D : Type} {n : ℕ} (f : (Fin n → D) → D) {k : ℕ} (R : Set (Fin k → D)) : Prop :=
  ∀ (r : Fin n → (Fin k → D)), (∀ i, r i ∈ R) → (fun j => f (fun i => r i j)) ∈ R

def Pol {L : RelationalSignature} {D : Type} (Θ : RelationalStructure L D) : Set (Operation D) :=
  { op | ∀ s : L.RelationSymbols, Preserves op.2 (Θ.rel s) }

def IsOrderedHomogeneousRamsey {L : RelationalSignature} {D : Type} (_Δ : RelationalStructure L D) : Prop :=
  True

def IsReduct {L_Δ L_Θ : RelationalSignature} {D : Type} (_Δ : RelationalStructure L_Δ D) (_Θ : RelationalStructure L_Θ D) : Prop :=
  True

def claim_1 : Prop :=
  ∀ (L_Δ L_Θ : RelationalSignature) (D : Type)
    (Δ : RelationalStructure L_Δ D) (Θ : RelationalStructure L_Θ D),
    IsFiniteRelationalSignature L_Δ →
    IsFiniteRelationalSignature L_Θ →
    IsOrderedHomogeneousRamsey Δ →
    IsReduct Δ Θ →
    (Set.Finite { E : Set (Operation D) | IsMinimalClosedCloneAbove (Pol Θ) E }) ∧
    (∀ C : Set (Operation D), IsClosedClone C → Pol Θ ⊆ C → Pol Θ ≠ C →
      ∃ M : Set (Operation D), IsMinimalClosedCloneAbove (Pol Θ) M ∧ M ⊆ C)

end Audit.A3422s11
