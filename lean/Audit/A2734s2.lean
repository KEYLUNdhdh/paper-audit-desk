import Mathlib

set_option autoImplicit false

namespace Audit.A2734s2

def claim_1 : Prop :=
  ∀ (Z : Type) [AddCommGroup Z] (A B : Finset Z) (G : Finset (Z × Z)),
    (∀ p ∈ G, p.1 ∈ A ∧ p.2 ∈ B) →
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 bp0 bp1 bp2 bp3 : Z,
      a0 ∈ A → a1 ∈ A → a2 ∈ A → a3 ∈ A →
      b0 ∈ B → b1 ∈ B → b2 ∈ B → b3 ∈ B →
      bp0 ∈ B → bp1 ∈ B → bp2 ∈ B → bp3 ∈ B →
      (a0, b0) ∈ G → (a0, bp0) ∈ G →
      (a1, b1) ∈ G → (a1, bp1) ∈ G →
      (a2, b2) ∈ G → (a2, bp2) ∈ G →
      (a3, b3) ∈ G → (a3, bp3) ∈ G →
      (a0 + b0, a0 + bp0) = (a1 + b1, a1 + bp1) →
      (b0, bp0) = (b1, bp1) →
      (b1, bp1) = (b2, bp2) →
      (a2 + b2, bp2) = (a3 + b3, bp3) →
      a0 + b0 = a1 + b1 ∧ a0 + bp0 = a1 + bp1 ∧ b1 = b2 ∧ b2 = bp2

end Audit.A2734s2
