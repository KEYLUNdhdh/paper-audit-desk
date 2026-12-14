import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s16

def PreservesRel {D : Type} {n : ℕ} (R : (Fin n → D) → Prop) (f : D → D) : Prop :=
  ∀ a : Fin n → D, R a → R (f ∘ a)
def PreservesAll {D : Type} (Rel : (n : ℕ) → ((Fin n → D) → Prop)) (f : D → D) : Prop :=
  ∀ n, PreservesRel (Rel n) f
def ClosedDiscrete {D : Type} (S : Set (D → D)) : Prop :=
  ∀ f : D → D, (∀ F : Finset D, ∃ g ∈ S, ∀ x ∈ F, g x = f x) → f ∈ S
def IsClosedMonoid {D : Type} (S : Set (D → D)) : Prop :=
  (∀ f ∈ S, ∀ g ∈ S, f ∘ g ∈ S) ∧ (fun x : D => x) ∈ S ∧ ClosedDiscrete S
def SmallestClosedMonoidContaining {D : Type} (F : Set (D → D)) : Set (D → D) :=
  ⋂₀ {M : Set (D → D) | IsClosedMonoid M ∧ F ⊆ M}
def claim_1 : Prop :=
  ∀ (D : Type) (Rel : (n : ℕ) → ((Fin n → D) → Prop)) (F : Set (D → D)),
    (∀ f ∈ F, PreservesAll Rel f) →
    ∀ g ∈ SmallestClosedMonoidContaining F, PreservesAll Rel g

end Audit.A3422s16
