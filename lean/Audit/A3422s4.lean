import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s4

def OrbitEq {D : Type*} (Aut : (D → D) → Prop) {n : ℕ} (x y : Fin n → D) : Prop :=
  ∃ α : D → D, Aut α ∧ Function.Bijective α ∧ ∀ j : Fin n, α (x j) = y j

def OrbitReps {D : Type*} (Aut : (D → D) → Prop) (o : ℕ) : Prop :=
  ∃ reps : Fin o → (Fin 2 → D),
    (∀ i j : Fin o, i ≠ j → ¬ OrbitEq Aut (reps i) (reps j)) ∧
    ∀ x : Fin 2 → D, ∃ i : Fin o, OrbitEq Aut x (reps i)

def Preserves {D : Type*} (Rels : ∀ k : ℕ, (Fin k → D) → Prop) {m : ℕ}
    (op : (Fin m → D) → D) : Prop :=
  ∀ (k : ℕ) (r : Fin m → (Fin k → D)), (∀ i : Fin m, Rels k (r i)) →
    Rels k (fun j => op (fun i => r i j))

def EndClone {D : Type*} (Rels : ∀ k : ℕ, (Fin k → D) → Prop) :
    ∀ m : ℕ, ((Fin m → D) → D) → Prop :=
  fun m op => Preserves Rels op

def IsClosedClone {D : Type*} (C : ∀ m : ℕ, ((Fin m → D) → D) → Prop) : Prop :=
  (∀ (m : ℕ) (i : Fin m), C m (fun x => x i)) ∧
  (∀ (m p : ℕ) (f : (Fin p → D) → D), C p f →
    ∀ gs : Fin p → ((Fin m → D) → D), (∀ i : Fin p, C m (gs i)) →
    C m (fun x => f (fun i => gs i x))) ∧
  (∀ (m : ℕ) (g : (Fin m → D) → D),
    (∀ F : Finset (Fin m → D), ∃ h : (Fin m → D) → D, C m h ∧ ∀ x ∈ F, h x = g x) →
    C m g)

def CloneLE {D : Type*} (C E : ∀ m : ℕ, ((Fin m → D) → D) → Prop) : Prop :=
  ∀ (m : ℕ) (op : (Fin m → D) → D), C m op → E m op

def CloneEq {D : Type*} (C E : ∀ m : ℕ, ((Fin m → D) → D) → Prop) : Prop :=
  ∀ (m : ℕ) (op : (Fin m → D) → D), C m op ↔ E m op

def MinimalAboveEnd {D : Type*} (Rels : ∀ k : ℕ, (Fin k → D) → Prop)
    (C : ∀ m : ℕ, ((Fin m → D) → D) → Prop) : Prop :=
  IsClosedClone C ∧ CloneLE (EndClone Rels) C ∧ ¬ CloneLE C (EndClone Rels) ∧
  ∀ E : ∀ m : ℕ, ((Fin m → D) → D) → Prop, IsClosedClone E →
    CloneLE (EndClone Rels) E → ¬ CloneLE E (EndClone Rels) → CloneLE E C →
    CloneEq E C

def GeneratedByEnd {D : Type*} (Rels : ∀ k : ℕ, (Fin k → D) → Prop)
    (C : ∀ m : ℕ, ((Fin m → D) → D) → Prop) {a : ℕ} (f : (Fin a → D) → D) : Prop :=
  IsClosedClone C ∧ CloneLE (EndClone Rels) C ∧ C a f ∧
  ∀ E : ∀ m : ℕ, ((Fin m → D) → D) → Prop, IsClosedClone E →
    CloneLE (EndClone Rels) E → E a f → CloneLE C E

def claim_1 : Prop :=
  ∀ (D : Type*) (Aut : (D → D) → Prop) (Rels : ∀ k : ℕ, (Fin k → D) → Prop)
    (o : ℕ), OrbitReps Aut o →
    ∀ C : ∀ m : ℕ, ((Fin m → D) → D) → Prop, MinimalAboveEnd Rels C →
    ∃ a : ℕ, a ≤ 2 * o - 1 ∧ ∃ f : (Fin a → D) → D, GeneratedByEnd Rels C f

end Audit.A3422s4
