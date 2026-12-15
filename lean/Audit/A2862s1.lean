import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2862s1

structure Matroid where
  ground : Finset Nat
  rank : Finset Nat → Nat
  mu : Nat → Nat
  initialDescendingFlagCount : Nat → Nat

def claim_1 : Prop :=
  ∀ (M : Matroid) (r n k : Nat),
    M.rank M.ground = r + 1 →
    M.ground = Finset.Icc 0 n →
    0 ≤ k →
    k ≤ r →
    M.mu k = M.initialDescendingFlagCount k

end Audit.A2862s1
