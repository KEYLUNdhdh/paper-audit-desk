import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s4

def PreservesOp {D : Type} {p k : ℕ} (f : (Fin p → D) → D) (R : Set (Fin k → D)) : Prop :=
  ∀ r : Fin p → (Fin k → D), (∀ i, r i ∈ R) → (fun j => f (fun i => r i j)) ∈ R

def PreservesUnary {D : Type} {k : ℕ} (f : D → D) (R : Set (Fin k → D)) : Prop :=
  PreservesOp (fun x => f (x ⟨0, Nat.zero_lt_one⟩)) R

def IsAut {D : Type} (rel : ∀ k : ℕ, Set (Fin k → D)) (α : Equiv.Perm D) : Prop :=
  ∀ k : ℕ, ∀ a : Fin k → D, a ∈ rel k ↔ (fun i => α (a i)) ∈ rel k

def OrbitOf {D : Type} (rel : ∀ k : ℕ, Set (Fin k → D)) {k : ℕ} (a : Fin k → D) : Set (Fin k → D) :=
  {b | ∃ α : Equiv.Perm D, IsAut rel α ∧ b = fun i => α (a i)}

abbrev Op (D : Type) := Σ p : ℕ, (Fin p → D) → D

def IsClosedClone {D : Type} (C : Set (Op D)) : Prop :=
  (∀ (p : ℕ) (i : Fin p), (⟨p, fun x => x i⟩ : Op D) ∈ C) ∧
  (∀ (p q : ℕ) (f : (Fin p → D) → D) (g : Fin p → (Fin q → D) → D),
    (⟨p, f⟩ : Op D) ∈ C → (∀ i, (⟨q, g i⟩ : Op D) ∈ C) →
    (⟨q, fun x => f (fun i => g i x)⟩ : Op D) ∈ C) ∧
  (∀ (p : ℕ) (f : (Fin p → D) → D),
    (∀ F : Finset (Fin p → D), ∃ g : (Fin p → D) → D, (⟨p, g⟩ : Op D) ∈ C ∧ ∀ x ∈ F, g x = f x) →
    (⟨p, f⟩ : Op D) ∈ C)

def EndOps {D : Type} (rel : ∀ k : ℕ, Set (Fin k → D)) : Set (Op D) :=
  {op | ∃ f : D → D, op = ⟨1, fun x => f (x ⟨0, Nat.zero_lt_one⟩)⟩ ∧
    ∀ k : ℕ, PreservesUnary f (rel k)}

def IsMinimalAbove {D : Type} (C K : Set (Op D)) : Prop :=
  C ⊂ K ∧ ∀ E : Set (Op D), IsClosedClone E → C ⊂ E → E ⊆ K → E = K

def GeneratedByWithEnd {D : Type} (rel : ∀ k : ℕ, Set (Fin k → D)) {p : ℕ}
    (f : (Fin p → D) → D) (K : Set (Op D)) : Prop :=
  IsClosedClone K ∧ EndOps rel ⊆ K ∧ (⟨p, f⟩ : Op D) ∈ K ∧
    ∀ E : Set (Op D), IsClosedClone E → EndOps rel ⊆ E → (⟨p, f⟩ : Op D) ∈ E → K ⊆ E

def claim_1 : Prop :=
  ∀ (D : Type) (rel : ∀ k : ℕ, Set (Fin k → D)),
    (Set.range (OrbitOf rel : (Fin 2 → D) → Set (Fin 2 → D))).Finite →
    ∀ K : Set (Op D), IsClosedClone K → IsMinimalAbove (EndOps rel) K →
      ∃ (p : ℕ) (f : (Fin p → D) → D),
        p ≤ 2 * (Set.range (OrbitOf rel : (Fin 2 → D) → Set (Fin 2 → D))).ncard - 1 ∧
        GeneratedByWithEnd rel f K

end Audit.A3422s4
