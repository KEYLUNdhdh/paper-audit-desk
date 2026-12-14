import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s12

def IsAutFor {D : Type} (Rel : (n : ℕ) → ((Fin n → D) → Prop)) (e : D ≃ D) : Prop :=
  ∀ n (a : Fin n → D), Rel n a ↔ Rel n (e ∘ a)
def claim_1 : Prop :=
  ∀ (D : Type) (RelTheta RelDelta : (n : ℕ) → ((Fin n → D) → Prop)),
    (∀ (n : ℕ) (a : Fin n → D) (e : D ≃ D), IsAutFor RelDelta e →
      (RelTheta n a ↔ RelTheta n (e ∘ a))) →
    {e : D ≃ D | IsAutFor RelDelta e} ⊆ {e : D ≃ D | IsAutFor RelTheta e}

end Audit.A3422s12
