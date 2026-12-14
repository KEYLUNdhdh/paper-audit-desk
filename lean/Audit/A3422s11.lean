import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s11

def PreservesOp {D : Type} (Rel : (n : ℕ) → ((Fin n → D) → Prop)) (op : Σ n : ℕ, (Fin n → D) → D) : Prop :=
  ∀ (m : ℕ) (rows : Fin op.1 → (Fin m → D)), (∀ i, Rel m (rows i)) →
    Rel m (fun j => op.2 (fun i => rows i j))
def IsClosedClone {D : Type} (C : Set (Σ n : ℕ, (Fin n → D) → D)) : Prop :=
  (∀ (n : ℕ) (i : Fin n), (⟨n, fun a => a i⟩ : Σ n : ℕ, (Fin n → D) → D) ∈ C) ∧
  (∀ (m n : ℕ) (f : (Fin m → D) → D) (gs : Fin m → (Fin n → D) → D),
    (⟨m, f⟩ : Σ n : ℕ, (Fin n → D) → D) ∈ C → (∀ i, (⟨n, gs i⟩ : Σ n : ℕ, (Fin n → D) → D) ∈ C) →
    (⟨n, fun a => f (fun i => gs i a)⟩ : Σ n : ℕ, (Fin n → D) → D) ∈ C) ∧
  (∀ (n : ℕ) (f : (Fin n → D) → D),
    (∀ F : Finset (Fin n → D), ∃ g : (Fin n → D) → D,
      (⟨n, g⟩ : Σ n : ℕ, (Fin n → D) → D) ∈ C ∧ ∀ a ∈ F, g a = f a) →
    (⟨n, f⟩ : Σ n : ℕ, (Fin n → D) → D) ∈ C)
def MinimalCloneAbove {D : Type} (Base C : Set (Σ n : ℕ, (Fin n → D) → D)) : Prop :=
  Base ⊂ C ∧ ∀ E : Set (Σ n : ℕ, (Fin n → D) → D), IsClosedClone E → Base ⊂ E → E ⊆ C → E = C
def claim_1 : Prop :=
  ∀ (D : Type) (RelTheta RelDelta : (n : ℕ) → ((Fin n → D) → Prop))
    (hThetaFiniteSignature : Prop) (hDeltaOrdered : Prop) (hDeltaHomogeneous : Prop)
    (hDeltaRamsey : Prop) (hDeltaFiniteSignature : Prop) (hThetaReductOfDelta : Prop),
    (hThetaFiniteSignature ∧ hDeltaOrdered ∧ hDeltaHomogeneous ∧ hDeltaRamsey ∧
      hDeltaFiniteSignature ∧ hThetaReductOfDelta) →
    Set.Finite {C : Set (Σ n : ℕ, (Fin n → D) → D) |
      IsClosedClone C ∧ MinimalCloneAbove {op | PreservesOp RelTheta op} C} ∧
    ∀ C : Set (Σ n : ℕ, (Fin n → D) → D), IsClosedClone C →
      {op | PreservesOp RelTheta op} ⊆ C →
      ∃ M : Set (Σ n : ℕ, (Fin n → D) → D),
        IsClosedClone M ∧ MinimalCloneAbove {op | PreservesOp RelTheta op} M ∧ M ⊆ C

end Audit.A3422s11
