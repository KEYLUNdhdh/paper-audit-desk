import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s21

def FOp (D : Type) := Σ n : Nat, (Fin n → D) → D

def Rel (D : Type) := Σ m : Nat, (Fin m → D) → Prop

def PreservesOp {D : Type} (f : FOp D) (R : Rel D) : Prop :=
  ∀ rows : Fin f.1 → (Fin R.1 → D), (∀ i, R.2 (rows i)) →
    R.2 (fun j => f.2 (fun i => rows i j))

def IsClone {D : Type} (C : Set (FOp D)) : Prop :=
  (∀ (n : Nat) (i : Fin n), (⟨n, fun x => x i⟩ : FOp D) ∈ C) ∧
  (∀ (n m : Nat) (f : (Fin n → D) → D) (g : Fin n → (Fin m → D) → D),
    (⟨n, f⟩ : FOp D) ∈ C → (∀ i, (⟨m, g i⟩ : FOp D) ∈ C) →
    (⟨m, fun x => f (fun i => g i x)⟩ : FOp D) ∈ C)

def IsClosedClone {D : Type} (C : Set (FOp D)) : Prop :=
  IsClone C ∧
  (∀ f : FOp D,
    (∀ s : Finset (Fin f.1 → D), ∃ g ∈ C, ∃ h : g.1 = f.1,
      ∀ x ∈ s, g.2 (fun j => x (Fin.cast h j)) = f.2 x) → f ∈ C)

def PolSet {D : Type} (ℛ : Set (Rel D)) : Set (FOp D) :=
  {f | ∀ R ∈ ℛ, PreservesOp f R}

def SmallestClosedCloneContaining {D : Type} (F : Set (FOp D)) : Set (FOp D) :=
  ⋂₀ {C : Set (FOp D) | IsClosedClone C ∧ F ⊆ C}

def claim_1 : Prop :=
  ∀ (D : Type) (ℛ : Set (Rel D)),
    (∀ (n : Nat) (i : Fin n), (⟨n, fun x => x i⟩ : FOp D) ∈ PolSet ℛ) ∧
    (∀ (n m : Nat) (f : (Fin n → D) → D) (g : Fin n → (Fin m → D) → D),
      (⟨n, f⟩ : FOp D) ∈ PolSet ℛ → (∀ i, (⟨m, g i⟩ : FOp D) ∈ PolSet ℛ) →
      (⟨m, fun x => f (fun i => g i x)⟩ : FOp D) ∈ PolSet ℛ) ∧
    IsClosedClone (PolSet ℛ) ∧
    (∀ (F : Set (FOp D)) (S : Set (Rel D)),
      (∀ f ∈ F, ∀ R ∈ S, PreservesOp f R) →
      ∀ g ∈ SmallestClosedCloneContaining F, ∀ R ∈ S, PreservesOp g R)

end Audit.A3422s21
