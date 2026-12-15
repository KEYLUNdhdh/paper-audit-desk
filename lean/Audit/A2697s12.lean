import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2697s12

def IsLeftBrace (B : Type) [AddCommGroup B] [Group B] : Prop :=
  ∀ a b c : B, a * (b + c) + a = a * b + a * c

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (B : Type) [AddCommGroup B] [Group B] [Finite B],
    IsLeftBrace B →
    Nonempty (B ≃+ (Fin m → ZMod p)) →
    m + 1 ≤ p →
    ∀ x : B, orderOf x = p ∧ addOrderOf x = p

end Audit.A2697s12
