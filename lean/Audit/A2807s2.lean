import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2807s2

inductive MorphGen {Ob I : Type} (r : I → Ob → Ob) (s : I → Ob → (I → ℤ) → (I → ℤ)) :
    Ob → Ob → ((I → ℤ) → (I → ℤ)) → Prop where
  | idMor (X : Ob) : MorphGen r s X X id
  | genMor (X : Ob) (i : I) : MorphGen r s X (r i X) (s i X)
  | compMor {X Y Z : Ob} {f g : (I → ℤ) → (I → ℤ)} :
      MorphGen r s X Y f → MorphGen r s Y Z g → MorphGen r s X Z (g ∘ f)

def claim_1 : Prop :=
  ∀ (Ob I : Type) [Nonempty Ob] [Fintype I]
    (Delta : Ob → Set (I → ℤ)) (alpha : I → I → ℤ)
    (r : I → Ob → Ob) (s : I → Ob → (I → ℤ) → (I → ℤ)),
    (∀ (X : Ob) (i : I),
      Delta X ∩ {z | ∃ n : ℤ, z = n • alpha i} = {alpha i, -alpha i}) →
    (∀ (X : Ob) (i : I), s i X '' Delta X = Delta (r i X)) →
    ∀ X : Ob,
      {y | ∃ (Y : Ob) (i : I) (w : (I → ℤ) → (I → ℤ)),
        MorphGen r s Y X w ∧ w (alpha i) = y} ⊆ Delta X

end Audit.A2807s2
