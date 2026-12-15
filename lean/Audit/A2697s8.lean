import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2697s8

class LeftBrace (B : Type*) extends AddCommGroup B, Group B where
  brace_law : ∀ a b c : B, a * (b + c) + a = a * b + a * c

def lamFun {B : Type*} [LeftBrace B] (g : B) : B → B := fun h => g * h - g

def claim_1 : Prop :=
  ∀ (B : Type*) [LeftBrace B], ∀ g : B,
    (∀ b c : B, lamFun g (b + c) = lamFun g b + lamFun g c) ∧
    Function.Bijective (lamFun g)

end Audit.A2697s8
