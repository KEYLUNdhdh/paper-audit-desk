import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s3

def OrbitEq (D : Type) (AutD : (D → D) → Prop) (n : ℕ) (s t : Fin n → D) : Prop :=
  ∃ α : D → D, AutD α ∧ ∀ i : Fin n, α (s i) = t i

def IntersectsPrecisely (D : Type) (AutD : (D → D) → Prop) (n : ℕ)
    (R : (Fin n → D) → Prop) (m : ℕ) : Prop :=
  ∃ s : Fin m → (Fin n → D),
    (∀ i : Fin m, R (s i)) ∧
    (∀ i j : Fin m, i ≠ j → ¬ OrbitEq D AutD n (s i) (s j)) ∧
    (∀ t : Fin n → D, R t → ∃ i : Fin m, OrbitEq D AutD n t (s i))

def Violates (D : Type) (n p : ℕ) (R : (Fin n → D) → Prop)
    (f : (Fin p → D) → D) : Prop :=
  ∃ r : Fin p → (Fin n → D),
    (∀ i : Fin p, R (r i)) ∧ ¬ R (fun j : Fin n => f (fun i : Fin p => r i j))

def GeneratesOverTheta (D : Type) (AutD : (D → D) → Prop) (p m : ℕ)
    (f : (Fin p → D) → D) (g : (Fin m → D) → D) : Prop :=
  ∃ (idx : Fin p → Fin m) (αs : Fin p → (D → D)),
    (∀ i : Fin p, AutD (αs i)) ∧
    ∀ x : Fin m → D, g x = f (fun i : Fin p => αs i (x (idx i)))

def claim_1 : Prop :=
  ∀ (D : Type) (AutD : (D → D) → Prop) (n m p : ℕ),
    m ≥ 1 →
    ∀ (R : (Fin n → D) → Prop) (f : (Fin p → D) → D),
      IntersectsPrecisely D AutD n R m →
      Violates D n p R f →
      ∃ g : (Fin m → D) → D,
        GeneratesOverTheta D AutD p m f g ∧ Violates D n m R g

end Audit.A3422s3
