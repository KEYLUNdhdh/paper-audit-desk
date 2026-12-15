import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s3

def PreservesOp {D : Type} {p k : ℕ} (f : (Fin p → D) → D) (R : Set (Fin k → D)) : Prop :=
  ∀ r : Fin p → (Fin k → D), (∀ i, r i ∈ R) → (fun j => f (fun i => r i j)) ∈ R

def ViolatesOp {D : Type} {p k : ℕ} (f : (Fin p → D) → D) (R : Set (Fin k → D)) : Prop :=
  ∃ r : Fin p → (Fin k → D), (∀ i, r i ∈ R) ∧ (fun j => f (fun i => r i j)) ∉ R

def IsAut {D : Type} (rel : ∀ k : ℕ, Set (Fin k → D)) (α : Equiv.Perm D) : Prop :=
  ∀ k : ℕ, ∀ a : Fin k → D, a ∈ rel k ↔ (fun i => α (a i)) ∈ rel k

def OrbitOf {D : Type} (rel : ∀ k : ℕ, Set (Fin k → D)) {k : ℕ} (a : Fin k → D) : Set (Fin k → D) :=
  {b | ∃ α : Equiv.Perm D, IsAut rel α ∧ b = fun i => α (a i)}

def OrbitsMeeting {D : Type} (rel : ∀ k : ℕ, Set (Fin k → D)) {k : ℕ} (R : Set (Fin k → D)) : Set (Set (Fin k → D)) :=
  {o | ∃ a : Fin k → D, a ∈ R ∧ o = OrbitOf rel a}

abbrev Op (D : Type) := Σ p : ℕ, (Fin p → D) → D

def IsClosedClone {D : Type} (C : Set (Op D)) : Prop :=
  (∀ (p : ℕ) (i : Fin p), (⟨p, fun x => x i⟩ : Op D) ∈ C) ∧
  (∀ (p q : ℕ) (f : (Fin p → D) → D) (g : Fin p → (Fin q → D) → D),
    (⟨p, f⟩ : Op D) ∈ C → (∀ i, (⟨q, g i⟩ : Op D) ∈ C) →
    (⟨q, fun x => f (fun i => g i x)⟩ : Op D) ∈ C) ∧
  (∀ (p : ℕ) (f : (Fin p → D) → D),
    (∀ F : Finset (Fin p → D), ∃ g : (Fin p → D) → D, (⟨p, g⟩ : Op D) ∈ C ∧ ∀ x ∈ F, g x = f x) →
    (⟨p, f⟩ : Op D) ∈ C)

def GeneratesOver {D : Type} (rel : ∀ k : ℕ, Set (Fin k → D)) {p m : ℕ}
    (f : (Fin p → D) → D) (g : (Fin m → D) → D) : Prop :=
  ∀ C : Set (Op D), IsClosedClone C → (⟨p, f⟩ : Op D) ∈ C →
    (∀ α : Equiv.Perm D, IsAut rel α →
      (⟨1, fun x => α (x ⟨0, Nat.zero_lt_one⟩)⟩ : Op D) ∈ C) →
    (⟨m, g⟩ : Op D) ∈ C

def claim_1 : Prop :=
  ∀ (D : Type) (rel : ∀ k : ℕ, Set (Fin k → D)) (m n p : ℕ),
    m ≥ 1 →
    ∀ (R : Set (Fin n → D)),
      (OrbitsMeeting rel R).ncard = m →
      ∀ (f : (Fin p → D) → D), ViolatesOp f R →
        ∃ g : (Fin m → D) → D, GeneratesOver rel f g ∧ ViolatesOp g R

end Audit.A3422s3
