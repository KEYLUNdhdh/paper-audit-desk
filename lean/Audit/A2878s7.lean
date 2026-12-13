import Mathlib

set_option autoImplicit false

namespace Audit.A2878s7

noncomputable def paperChi {W : Type} (H : SimpleGraph W) : ℕ :=
  sInf {n | Nonempty (H.Coloring (Fin n))}

def claim_1 : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (F : SimpleGraph V) (H : SimpleGraph W) (s : ℕ),
    (∃ φ : V → Fin s, ∀ ⦃a b : V⦄, F.Adj a b → φ a ≠ φ b) ↔ s ≥ paperChi H

end Audit.A2878s7
