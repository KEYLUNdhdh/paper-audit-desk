import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559s1

def claim_1 : Prop :=
  ∀ (N M : ℕ) (onDiagram boundary : ℕ → ℕ → Prop)
    (Qdist : ℕ → ℕ → RatFunc ℂ) (Qsys : Finset ℕ → Finset ℕ → RatFunc ℂ),
    (∀ a s, onDiagram a s → ∃ p : Polynomial ℂ, Qdist a s = p) →
    (∀ a s, onDiagram a s → boundary a s → Qdist a s = 1) →
    boundary N M →
    ∀ A J : Finset ℕ, A ⊆ Finset.range N → J ⊆ Finset.range M →
      ∃ p : Polynomial ℂ, Qsys A J = p

end Audit.A3559s1
