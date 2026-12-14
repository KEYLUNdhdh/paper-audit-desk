import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s13

def PreservesRel {D : Type} {n : ℕ} (R : (Fin n → D) → Prop) (f : D → D) : Prop :=
  ∀ a : Fin n → D, R a → R (f ∘ a)
def PreservesAll {D : Type} (Rel : (n : ℕ) → ((Fin n → D) → Prop)) (f : D → D) : Prop :=
  ∀ n, PreservesRel (Rel n) f
def IsAutFor {D : Type} (Rel : (n : ℕ) → ((Fin n → D) → Prop)) (e : D ≃ D) : Prop :=
  ∀ n (a : Fin n → D), Rel n a ↔ Rel n (e ∘ a)
def claim_1 : Prop :=
  ∀ (D : Type) (Rel : (n : ℕ) → ((Fin n → D) → Prop)) (α : D ≃ D),
    IsAutFor Rel α ↔ PreservesAll Rel α ∧ PreservesAll Rel α.symm

end Audit.A3422s13
