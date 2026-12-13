import Mathlib

set_option autoImplicit false

namespace Audit.A3110s2

def PaperAut (H : Type) : Type :=
  {f : H → H // Function.Bijective f}

def claim_1 : Prop :=
  ∀ (H K : Type) [Group H] [Fintype H] [Group K] [Fintype K],
    Nat.Coprime (Nat.card H) (Nat.card K) →
      Nonempty (PaperAut H × PaperAut K ≃ PaperAut (H × K))

end Audit.A3110s2
