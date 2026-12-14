import Mathlib

set_option autoImplicit false

namespace Audit.A3348s77

structure RSContext (K : Type) (n : Nat) where
  degree : K → Nat
  distance : K → Nat

def IsDeepHole (K : Type) (n k : Nat) (ctx : RSContext K n) (u : K) : Prop :=
  ctx.distance u = n - k

def claim_1 : Prop :=
  ∀ (K : Type) (n k : Nat) (ctx : RSContext K n) (u : K),
    ctx.degree u = k →
    k ≤ ctx.degree u →
    ctx.degree u ≤ n - 1 →
    IsDeepHole K n k ctx u

end Audit.A3348s77
