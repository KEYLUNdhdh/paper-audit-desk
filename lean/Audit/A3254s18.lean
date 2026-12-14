import Mathlib

set_option autoImplicit false

namespace Audit.A3254s18

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (A B : Set F),
    Set.Finite A → Set.Finite B →
    let f : F → F → F := fun a b => a ^ 2 + a * b
    let img : Set F := {y | ∃ a ∈ A, ∃ b ∈ B, f a b = y}
    let E : Set (F × F × F × F) :=
      {p | p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2.1 ∈ A ∧ p.2.2.2 ∈ B ∧
        f p.1 p.2.1 = f p.2.2.1 p.2.2.2}
    (Set.ncard A : ℝ) * (Set.ncard B : ℝ) ≤
      (Set.ncard img : ℝ) ^ ((1 : ℝ) / 2) * (Set.ncard E : ℝ) ^ ((1 : ℝ) / 2)

end Audit.A3254s18
