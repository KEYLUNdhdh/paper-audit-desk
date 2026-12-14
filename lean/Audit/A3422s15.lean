import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s15

def PreservesRel {D : Type} {n : ℕ} (R : (Fin n → D) → Prop) (f : D → D) : Prop :=
  ∀ a : Fin n → D, R a → R (f ∘ a)
def PreservesAll {D : Type} (Rel : (n : ℕ) → ((Fin n → D) → Prop)) (f : D → D) : Prop :=
  ∀ n, PreservesRel (Rel n) f
def ClosedDiscrete {D : Type} (S : Set (D → D)) : Prop :=
  ∀ f : D → D, (∀ F : Finset D, ∃ g ∈ S, ∀ x ∈ F, g x = f x) → f ∈ S
def EndSet {D : Type} (Rel : (n : ℕ) → ((Fin n → D) → Prop)) : Set (D → D) :=
  {f | PreservesAll Rel f}
def claim_1 : Prop :=
  ∀ (D : Type) (Rel : (n : ℕ) → ((Fin n → D) → Prop)),
    (∀ f ∈ EndSet Rel, ∀ g ∈ EndSet Rel, f ∘ g ∈ EndSet Rel) ∧
    (fun x : D => x) ∈ EndSet Rel ∧ ClosedDiscrete (EndSet Rel)

end Audit.A3422s15
