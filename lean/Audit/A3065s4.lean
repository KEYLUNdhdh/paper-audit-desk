import Mathlib

set_option autoImplicit false

namespace Audit.A3065s4

def preimageSet {X Y : Type} (f : X → Y) (s : Set Y) : Set X :=
  Set.preimage f s

def claim_1 : Prop :=
  ∀ {X Y Z W : Type}
    (p : X → Y × Z) (eta : X → W)
    (A : Set Y) (B : Set Z) (C : Set W),
    preimageSet p (Set.prod A B) ⊆
      preimageSet eta C ∧
      preimageSet eta C ⊆
        preimageSet p (Set.prod A B) ∧
    ∀ {X Y Z W U : Type}
      (p : X → Y × Z × U) (eta : X → W)
      (A : Set Y) (B : Set Z) (D : Set U) (C : Set W),
      preimageSet p (Set.prod A (Set.prod B D)) ⊆
        preimageSet eta C

end Audit.A3065s4
