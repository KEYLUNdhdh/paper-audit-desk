import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s1

structure FourierLemmaData where
  G : Type
  group : AddCommGroup G
  finite : Fintype G
  S : Finset G
  Gamma : Finset G
  dimension : Nat
  energy : Nat → Nat → Nat

def claim_1 : Prop :=
  ∀ d : FourierLemmaData,
    ∀ k m t₁ t₂ : Nat,
      d.dimension + k = d.S.card →
      t₁ ≤ m →
      t₂ ≤ m →
      d.energy t₁ t₂ ≤ 4 ^ (k + m)

end Audit.A3491s1
