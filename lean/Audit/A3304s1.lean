import Mathlib

set_option autoImplicit false

namespace Audit.A3304s1

def claim_1 : Prop :=
  ∀ (α : Type) [PartialOrder α] [Fintype α],
    ∃ ψ : α → Finset (Fin (Fintype.card α)),
      Function.Injective ψ ∧ ∀ x y : α, x ≤ y ↔ ψ x ⊆ ψ y

end Audit.A3304s1
