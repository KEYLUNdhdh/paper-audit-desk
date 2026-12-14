import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s9

def PreservesRel {D : Type} {n : ℕ} (R : (Fin n → D) → Prop) (f : D → D) : Prop :=
  ∀ a : Fin n → D, R a → R (f ∘ a)
def PreservesAll {D : Type} (Rel : (n : ℕ) → ((Fin n → D) → Prop)) (f : D → D) : Prop :=
  ∀ n, PreservesRel (Rel n) f
def ClosedDiscrete {D : Type} (S : Set (D → D)) : Prop :=
  ∀ f : D → D, (∀ F : Finset D, ∃ g ∈ S, ∀ x ∈ F, g x = f x) → f ∈ S
def IsClosedMonoid {D : Type} (S : Set (D → D)) : Prop :=
  (∀ f ∈ S, ∀ g ∈ S, f ∘ g ∈ S) ∧ (fun x : D => x) ∈ S ∧ ClosedDiscrete S
def MinimalMonoidAbove {D : Type} (Base C : Set (D → D)) : Prop :=
  Base ⊂ C ∧ ∀ E : Set (D → D), IsClosedMonoid E → Base ⊂ E → E ⊆ C → E = C
def claim_1 : Prop :=
  ∀ (D : Type) (RelTheta RelDelta : (n : ℕ) → ((Fin n → D) → Prop))
    (hThetaFiniteSignature : Prop) (hDeltaOrdered : Prop) (hDeltaHomogeneous : Prop)
    (hDeltaFiniteSignature : Prop) (hDeltaRamsey : Prop) (hThetaReductOfDelta : Prop),
    (hThetaFiniteSignature ∧ hDeltaOrdered ∧ hDeltaHomogeneous ∧ hDeltaFiniteSignature ∧
      hDeltaRamsey ∧ hThetaReductOfDelta) →
    Set.Finite {C : Set (D → D) |
      IsClosedMonoid C ∧ MinimalMonoidAbove {f | PreservesAll RelTheta f} C} ∧
    ∀ C : Set (D → D), IsClosedMonoid C →
      {f | PreservesAll RelTheta f} ⊆ C →
      ∃ M : Set (D → D),
        IsClosedMonoid M ∧ MinimalMonoidAbove {f | PreservesAll RelTheta f} M ∧ M ⊆ C

end Audit.A3422s9
